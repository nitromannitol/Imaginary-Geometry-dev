import IGBlueprint.Lib.N46_2FinGlu

/-!
# Node 46.2: the mean on the samples with one pin disk

`Frame.Here k`: the event with the domain pinned in the disk `k`. On it the field is split outside the half-size disk:
`Frame.piece` applies the splitting lemma of 33.2 to the zero-boundary part `X` there, with the information `Frame.info`: the event,
the record, and the field without `X`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5FinPrj (cmb T_cmb)

variable {p : Seed} {S : Sight p} {i : ℕ}

instance : Inhabited Rec := ⟨0, fun _ => pole, fun _ => none, ⟨⊤, 0⟩⟩

namespace Frame

variable (F : Frame S i)

/-- The windows which are pinned in the disk `k`. -/
def _root_.IGBlueprint.Lib.N46_2Fin.PinAt (k : ℕ) : Set Window := {U | k ∈ Pins (out U) ∧ pinIx (out U) = k}

def Here (k : ℕ) : Set (WPField p.r) := {g | g ∈ F.E ∧ F.u (F.Z g) ∈ PinAt k}

theorem _root_.IGBlueprint.Lib.N46_2Fin.meas_pinAt (k : ℕ) : MeasurableSet (PinAt k) :=
  (measurable_out (measurable_pins k)).inter ((measurable_pinIx.comp measurable_out) (measurableSet_singleton k))

theorem meas_here (k : ℕ) : MeasurableSet (F.Here k) := F.mE.inter ((F.mu.comp F.mZ) (meas_pinAt k))

theorem here_disj {k l : ℕ} (h : k ≠ l) : Disjoint (F.Here k) (F.Here l) :=
  Set.disjoint_left.2 fun _ h1 h2 => h (h1.2.2.symm.trans h2.2.2)

theorem here_cover : ∀ᵐ g ∂wpField p.r, g ∈ F.E ↔ ∃ k, g ∈ F.Here k := by
  filter_upwards [F.ev, F.ok] with g h1 h2
  refine ⟨fun h => ⟨_, h, good_pin ?_, rfl⟩, fun ⟨k, h⟩ => h.1⟩
  obtain ⟨-, h4, h5⟩ := h2 (h1.1 h)
  rw [h4]; exact h5

/-- A pinned window lies outside the disk. -/
theorem _root_.IGBlueprint.Lib.N46_2Fin.pin_off {k : ℕ} {U : Window} (h : U ∈ PinAt k) {z : ℂ} (hz : z ∈ points U) : z ∉ points (disk k) := fun h1 => by
  have h2 := h.1.2.1.2 (subset_closure h1)
  rw [points_out] at h2
  exact h2 (subset_closure hz)

theorem _root_.IGBlueprint.Lib.N46_2Fin.pin_site {k : ℕ} {U : Window} (h : U ∈ PinAt k) : U ≤ site k := fun z hz => by
  have h1 := pin_off h hz
  have h2 : 0 < (pinBasis k).2 := h.1.1
  rw [points_disk] at h1
  show ¬ dist z (pinBasis k).1 ≤ (pinBasis k).2 / 2
  have h3 : (pinBasis k).2 ≤ dist z (pinBasis k).1 := not_lt.1 h1
  linarith

/-- The field without its zero-boundary part. -/
def rest {k : ℕ} (e : Ext k) (X : WPField p.r → PlaneField) (g : WPField p.r) : PlaneField :=
  F.fld g - e.map (restrictField (site k) (X g))

def info {k : ℕ} (e : Ext k) (X : WPField p.r → PlaneField) (g : WPField p.r) : Prop × Rec × PlaneField :=
  if g ∈ F.Here k then (True, F.Z g, F.rest e X g) else (False, default, 0)

theorem info_of {k : ℕ} {e : Ext k} {X : WPField p.r → PlaneField} {g : WPField p.r} (h : g ∈ F.Here k) :
    F.info e X g = (True, F.Z g, F.rest e X g) := ite_eq_left h

theorem info_iff {k : ℕ} {e : Ext k} {X : WPField p.r → PlaneField} {g : WPField p.r} : (F.info e X g).1 ↔ g ∈ F.Here k := by
  unfold info; split_ifs with h
  · exact iff_of_true trivial h
  · exact iff_of_false id h

theorem meas_rest (hr : 0 < p.r) {k : ℕ} (e : Ext k) {X : WPField p.r → PlaneField} (hX : Measurable X) : Measurable (F.rest e X) := by
  have h1 := e.measurable.comp ((N2_3R.measurable_restrictField (V := site k) le_top).comp hX)
  exact N2_3R.measurable_fld_iff.2 fun φ =>
    ((N25_2.measurable_eval φ).comp (F.measurable_fld hr)).sub ((N25_2.measurable_eval φ).comp h1)

theorem meas_info (hr : 0 < p.r) {k : ℕ} (e : Ext k) {X : WPField p.r → PlaneField} (hX : Measurable X) : Measurable (F.info e X) :=
  Measurable.ite (F.meas_here k) (measurable_const.prodMk (F.mZ.prodMk (F.meas_rest hr e hX))) measurable_const

/-- The domain, empty off the event. -/
def dom (q : Prop × Rec × PlaneField) : Window := if q.1 then F.u q.2.1 else ⊥

theorem meas_dom : Measurable F.dom :=
  Measurable.ite (measurableSet_setOfPred.2 measurable_fst) (F.mu.comp (measurable_fst.comp measurable_snd)) measurable_const

/-- What a test in the domain does. -/
theorem info_add (hr : 0 < p.r) (hS : S.Good) {k : ℕ} (e : Ext k) {X : WPField p.r → PlaneField}
    (hX : ∀ ψ : PlaneTest, tsupport ψ ⊆ points (site k) → ∀ᵐ g ∂wpField p.r, X (add ψ g) = X g + regular ⊤ ψ)
    (ψ : PlaneTest) (hψ : tsupport ψ ⊆ points (site k)) :
    ∀ᵐ g ∂wpField p.r, g ∈ F.Here k → tsupport ψ ⊆ points (F.u (F.Z g)) → F.info e X (add ψ g) = F.info e X g := by
  filter_upwards [F.moves hr hS ψ, hX ψ hψ] with g h1 h2 hg h3
  obtain ⟨a1, a2, a3⟩ := h1 hg.1 h3
  have h4 : add ψ g ∈ F.Here k := ⟨a1, by rw [a2]; exact hg.2⟩
  rw [F.info_of hg, F.info_of h4, a2]
  congr 2
  unfold rest
  have h5 : ∀ z ∈ points (disk k), ψ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => pin_off hg.2 (h3 h) hz
  rw [a3, h2, ext_reg e h5]
  abel

end Frame

/-- The coordinate of the zero-boundary part. -/
theorem zero_crd {O : Window} {X : WPField p.r → PlaneField} (hX : ∀ᵐ g ∂wpField p.r, HarmonicDist (g.rep - X g) (points O))
    (ψ : PlaneTest) (hψ : tsupport ψ ⊆ points O) : ∀ᵐ g ∂wpField p.r, X g (dirTest ψ) = crd ψ g := by
  filter_upwards [hX] with g h
  have h1 : g.rep (dirTest ψ) - X g (dirTest ψ) = 0 := N34_5FinPrj.harmonic_dir O.isOpen h hψ
  unfold crd; linarith

/-- **The projection test for the zero-boundary part.** -/
theorem Frame.projection (F : Frame S i) (hr : 0 < p.r) (hS : S.Good) {k : ℕ} (e : Ext k) {X : WPField p.r → PlaneField} (hXm : Measurable X)
    (hXh : ∀ᵐ g ∂wpField p.r, HarmonicDist (g.rep - X g) (points (site k)))
    (hX : ∀ ψ : PlaneTest, tsupport ψ ⊆ points (site k) → ∀ᵐ g ∂wpField p.r, X (add ψ g) = X g + regular ⊤ ψ) :
    ProjectionTest (wpField p.r) (observed (F.info e X)) (fun g => restrictField (site k) (X g)) 0
      (points ∘ fun g => F.dom (F.info e X g)) := by
  have hW := (N22_1Fin.isWPField_wpField hr).1
  intro n v hv u
  dsimp only
  have hI := F.meas_info hr e hXm
  have hv' := orth_up hv
  let w : Fin n → PlaneTest := fun j => up (v j)
  have hw : tsupport (cmb w u) ⊆ points (site k) := tsupport_cmb (fun j => by rw [tsupport_up]; exact (v j).tsupport_subset) u
  let Ψ : WPField p.r → (Prop × Rec × PlaneField) × Fld (site k) := fun g => (F.info e X g, remainder v 0 (restrictField (site k) (X g)))
  have hrem : Measurable fun g => remainder v 0 (restrictField (site k) (X g)) := by
    simp only [rem_up]
    exact (N2_3R.measurable_restrictField le_top).comp ((measurable_rem w).comp hXm)
  have hΨ : Measurable Ψ := hI.prodMk hrem
  let K : Set ((Prop × Rec × PlaneField) × Fld (site k)) := {q | q.1.1} ∩ {q | ∀ j, tsupport (w j) ⊆ points (F.u q.1.2.1)}
  have hK : MeasurableSet K := (measurableSet_setOfPred.2 (measurable_fst.comp measurable_fst)).inter
    ((F.mu.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))) (tests_meas w))
  have hKi : ∀ g, Ψ g ∈ K → g ∈ F.Here k ∧ ∀ j, tsupport (w j) ⊆ points (F.u (F.Z g)) := fun g hg => by
    have h1 := F.info_iff.1 hg.1
    refine ⟨h1, fun j => ?_⟩
    have h2 := hg.2 j
    have h3 : (F.info e X g).2.1 = F.Z g := by rw [F.info_of h1]
    rw [← h3]; exact h2
  have hinv : ∀ s : ℝ, ∀ᵐ g ∂wpField p.r, Ψ g ∈ K → Ψ (add (s • cmb w u) g) = Ψ g := fun s => by
    have e1 : s • cmb w u = cmb w (s • u) := by
      unfold cmb; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _
    rw [e1]
    have hw' : tsupport (cmb w (s • u)) ⊆ points (site k) := tsupport_cmb (fun j => by rw [tsupport_up]; exact (v j).tsupport_subset) _
    filter_upwards [F.info_add hr hS e hX (cmb w (s • u)) hw', hX _ hw'] with g h1 h2 hg
    obtain ⟨h3, h4⟩ := hKi g hg
    refine Prod.ext (h1 h3 (tsupport_cmb h4 _)) ?_
    show remainder v 0 (restrictField (site k) (X _)) = remainder v 0 (restrictField (site k) (X g))
    rw [rem_up, rem_up, h2, rem_add hv']
  have hY : ∀ᵐ g ∂wpField p.r, cis (∑ j, u j * coefficients v 0 (restrictField (site k) (X g)) j) = cis (crd (cmb w u) g) := by
    filter_upwards [zero_crd hXh (cmb w u) hw] with g h
    rw [← h, T_cmb]
    simp only [coeff_up]; rfl
  rcases n.eq_zero_or_pos with h0 | h0
  · subst h0
    refine ae_of_all _ fun g _ => ?_
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have h1 : cis 0 = 1 := by simp [cis]
    have h2 : charGaussian 0 0 = 1 := by simp [charGaussian]
    have h3 := condExp_const (μ := wpField p.r) (m := observed (F.info e X) ⊔ observed (remainder v 0 ∘ fun g => restrictField (site k) (X g)))
      (sup_le (measurable_iff_comap_le.1 hI) (measurable_iff_comap_le.1 hrem)) (1 : ℂ)
    rw [h1, h2]; exact congrFun h3 g
  have hKT : ∀ g, (∀ j, tsupport (v j) ⊆ points (F.dom (F.info e X g))) ↔ Ψ g ∈ K := fun g => by
    by_cases hg : g ∈ F.Here k
    · have h1 := F.info_of (e := e) (X := X) hg
      show _ ↔ (F.info e X g).1 ∧ ∀ j, tsupport (w j) ⊆ points (F.u (F.info e X g).2.1)
      rw [h1]
      simp only [Frame.dom, w, tsupport_up, true_and, ite_true]
    · refine iff_of_false (fun h => ?_) fun h => hg (hKi g h).1
      have h1 : F.dom (F.info e X g) = ⊥ := by unfold Frame.dom; rw [ite_eq_right fun h => hg (F.info_iff.1 h)]
      have h2 := h ⟨0, h0⟩
      rw [h1] at h2
      have h3 : (v ⟨0, h0⟩ : ℂ → ℝ) = 0 := tsupport_eq_empty_iff.1 (subset_empty_iff.1 h2)
      have h4 := hv ⟨0, h0⟩ ⟨0, h0⟩
      have h5 : ((v ⟨0, h0⟩ : ℂ → ℝ) + (v ⟨0, h0⟩ : ℂ → ℝ)) = (v ⟨0, h0⟩ : ℂ → ℝ) := by rw [h3, add_zero]
      have h6 : energy (points (site k)) (v ⟨0, h0⟩ : ℂ → ℝ) = 0 := by
        rw [h3]; simp [energy, QuantumZipper.dirichletEnergyOn]
      unfold dirPair at h4
      rw [h5, h6] at h4
      simp at h4
  have h := cond_abs (P := wpField p.r) (K := observed (F.info e X) ⊔ observed (remainder v 0 ∘ fun g => restrictField (site k) (X g)))
    (E := univ) MeasurableSet.univ.nullMeasurableSet
    (Ψ := Ψ) hK (ae_of_all _ fun _ _ => mem_univ _) (int_crd hr (cmb w u)) (c := charGaussian 0 (enr (cmb w u)))
    (fun B hB hBK => cm_cond hr hΨ hinv hB hBK) (sup_le (measurable_iff_comap_le.1 hI) (measurable_iff_comap_le.1 hrem))
    (fun D hD => ⟨D, by
      have hle : observed (F.info e X) ⊔ observed (remainder v 0 ∘ fun g => restrictField (site k) (X g)) ≤ observed Ψ := by
        have hc : Measurable[observed Ψ] Ψ := comap_measurable Ψ
        exact sup_le (measurable_iff_comap_le.1 (measurable_fst.comp hc)) (measurable_iff_comap_le.1 (measurable_snd.comp hc))
      exact hle _ hD, ae_of_all _ fun _ => Iff.rfl⟩)
    (T := {g | ∀ j, tsupport (v j) ⊆ points (F.dom (F.info e X g))}) ⟨_, le_sup_left (α := MeasurableSpace _) _
      ⟨_, F.meas_dom (N46_2Fin.tests_meas w), rfl⟩, ae_of_all _ fun g => by
        show (∀ j, tsupport (v j) ⊆ _) ↔ ∀ j, tsupport (w j) ⊆ _
        simp only [w, tsupport_up]⟩
    (ae_of_all _ hKT) (Y' := fun g => cis (∑ j, u j * coefficients v 0 (restrictField (site k) (X g)) j))
    (by rw [Measure.restrict_univ]; exact hY)
  rw [enr_cmb hv', Measure.restrict_univ] at h
  exact h

end IGBlueprint.Lib.N46_2Fin
