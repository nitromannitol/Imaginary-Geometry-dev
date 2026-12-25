import MoT.S03F4D
import MoT.S08HB

/-!
# 8h, part D: the pin is read off the exterior (hypothesis `hpin` of Lemma 6.2)

`meas_pinned`: a field on a random window is known if its tests of mass zero are known, and if a chart into the window is known in which the
field has the average zero for a fixed density of mass one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S08H

open Anc6 Sk08 IGBlueprint.Lib.N2_3

/-- A countable family of windows and tests of mass one. -/
theorem exists_units : ∃ T : Finset ℕ → PlaneTest, ∀ V : Window, (points V).Nonempty →
    ∃ s, tsupport (T s) ⊆ points V ∧ ∫ z, T s z = 1 := by
  have h : ∀ s : Finset ℕ, ∃ T : PlaneTest, (points (oWin s)).Nonempty → tsupport T ⊆ oSet s ∧ ∫ z, T z = 1 := fun s => by
    by_cases hs : (points (oWin s)).Nonempty
    · obtain ⟨b, hb⟩ := S03F4.exists_unit hs
      have e : ((asTest ⊤ b : PlaneTest) : ℂ → ℝ) = b := funext fun z => S03F1.asTest_apply (le_top : oWin s ≤ ⊤) b z
      exact ⟨asTest ⊤ b, fun _ => by rw [e]; exact ⟨b.tsupport_subset, hb⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose T hT using h
  refine ⟨T, fun V ⟨z, hz⟩ => ?_⟩
  obtain ⟨n, hn⟩ := exists_sn (isCompact_singleton (x := z)) (singleton_subset_iff.2 hz)
  obtain ⟨h1, h2⟩ := hT (sn V n) ⟨z, hn rfl⟩
  exact ⟨sn V n, h1.trans (oWin_sn_le V n), h2⟩

theorem read_eq {V : Window} (H : Fld V) {φ : PlaneTest} (h : tsupport φ ⊆ points V) : (⟨V, H⟩ : Patch).read φ = H (asTest V φ) := ite_eq_left h

theorem loc_const (W : Window) (c : ℝ) : LocallyIntegrableOn (fun _ : ℂ => c) (points W) := S03S2.loc_cont continuousOn_const

theorem int_asTest {V : Window} {φ : PlaneTest} (h : tsupport φ ⊆ points V) : ∫ z, asTest V φ z = ∫ z, φ z :=
  integral_congr_ae (Eventually.of_forall fun z => asTest_val φ h z)

theorem read_shift {V : Window} (H : Fld V) (c : ℝ) {φ : PlaneTest} (h : tsupport φ ⊆ points V) :
    (⟨V, H + regular V fun _ => c⟩ : Patch).read φ = (⟨V, H⟩ : Patch).read φ + c * ∫ z, φ z := by
  rw [read_eq _ h, read_eq _ h, S03S2.add_app, S03S2.reg_apply (loc_const V c), integral_const_mul, int_asTest h]

theorem read_sub {V : Window} (H : Fld V) {φ T : PlaneTest} (h : tsupport φ ⊆ points V) (hT : tsupport T ⊆ points V) (a : ℝ) :
    (⟨V, H⟩ : Patch).read (φ - a • T) = (⟨V, H⟩ : Patch).read φ - a * (⟨V, H⟩ : Patch).read T := by
  have hs : tsupport (φ - a • T : PlaneTest) ⊆ points V := by
    refine (closure_minimal (fun z hz => ?_) ((isClosed_tsupport φ).union (isClosed_tsupport T))).trans (union_subset h hT)
    by_contra hn
    rw [mem_union, not_or] at hn
    exact hz (show φ z - a * T z = 0 by
      rw [image_eq_zero_of_notMem_tsupport hn.1, image_eq_zero_of_notMem_tsupport hn.2, mul_zero, sub_zero])
  have e : asTest V (φ - a • T : PlaneTest) = asTest V φ - a • asTest V T := by
    ext z
    show _ = asTest V φ z - a * asTest V T z
    rw [asTest_val _ hs, asTest_val _ h, asTest_val _ hT]; rfl
  rw [read_eq _ hs, read_eq _ h, read_eq _ hT, e, map_sub, map_smul, smul_eq_mul]

theorem int_plane (φ : PlaneTest) : Integrable (φ : ℂ → ℝ) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport

section
variable {X : Type} [MeasurableSpace X]

theorem meas_sub_win {V : X → Window} (hV : Measurable V) (φ : PlaneTest) : MeasurableSet {x | tsupport φ ⊆ points (V x)} :=
  hV (measurableSet_subset_window φ.hasCompactSupport.isCompact)

/-- The case in which one test of mass one lies in all the windows. -/
theorem pinned_aux (γ : ℝ) {V : X → Window} (hV : Measurable V) {H : ∀ x, Fld (V x)}
    (h0 : ∀ φ : PlaneTest, ∫ z, φ z = 0 → Measurable fun x => (⟨V x, H x⟩ : Patch).read φ)
    {T : PlaneTest} (hT : ∀ x, tsupport T ⊆ points (V x)) (hT1 : ∫ z, T z = 1)
    {W : Window} {ρ : Test W} (hρ : ∫ z, ρ z = 1) {f : X → ℂ → ℂ} (hf : ∀ x, Conf (f x) W (V x))
    (hfm : ∀ z ∈ points W, Measurable fun x => f x z) (hpin : ∀ x, chg γ W (f x) (H x) ρ = 0) :
    Measurable fun x => (⟨V x, H x⟩ : Patch) := by
  set c : X → ℝ := fun x => (⟨V x, H x⟩ : Patch).read T with hc
  -- the field minus its average is known
  have h1 : Measurable fun x => (⟨V x, H x + regular (V x) fun _ => -c x⟩ : Patch) := by
    refine measurable_patch_iff.2 ⟨hV, fun φ => ?_⟩
    have hz : ∫ z, (φ - (∫ z, φ z) • T : PlaneTest) z = 0 := by
      have e : ∀ z, (φ - (∫ z, φ z) • T : PlaneTest) z = φ z - (∫ z, φ z) * T z := fun z => rfl
      simp only [e]
      rw [integral_sub (int_plane φ) ((int_plane T).const_mul _), integral_const_mul, hT1, mul_one, sub_self]
    refine (congrArg Measurable (funext fun x => ?_)).mp (meas_if (meas_sub_win hV φ) (h0 _ hz) (measurable_const (a := (0 : ℝ))))
    split_ifs with h
    · rw [read_shift _ _ h, read_sub _ h (hT x)]; ring
    · exact (ite_eq_right h).symm
  -- its average in the pinned chart is `-c`
  have h2 := meas_of_patch (S05M6.measurable_chg_patch γ h1 (measurable_const (a := W)) hf fun z => by
    by_cases hz : z ∈ points W
    · simpa only [indicator_of_mem hz] using hfm z hz
    · simpa only [indicator_of_notMem hz] using measurable_const)
  have h3 : Measurable c := by
    have h4 := (S03F1.measurable_eval ρ).comp h2
    refine (congrArg Measurable (funext fun x => ?_)).mp h4.neg
    show -(chg γ W (f x) (H x + regular (V x) fun _ => -c x) ρ) = c x
    rw [S03S2.chg_add γ (hf x) _ continuousOn_const, S03S2.add_app, hpin x, S03S2.reg_apply (loc_const W _), integral_const_mul, hρ]
    ring
  refine measurable_patch_iff.2 ⟨hV, fun φ => ?_⟩
  refine (congrArg Measurable (funext fun x => ?_)).mp (meas_if (meas_sub_win hV φ)
    (((measurable_patch_read φ).comp h1).add (h3.mul_const (∫ z, φ z))) (measurable_const (a := (0 : ℝ))))
  split_ifs with h
  · show (⟨V x, H x + regular (V x) fun _ => -c x⟩ : Patch).read φ + _ = _
    rw [read_shift _ _ h]; ring
  · exact (ite_eq_right h).symm

/-- **The pin is read off the window.** -/
theorem meas_pinned (γ : ℝ) {V : X → Window} (hV : Measurable V) {H : ∀ x, Fld (V x)}
    (h0 : ∀ φ : PlaneTest, ∫ z, φ z = 0 → Measurable fun x => (⟨V x, H x⟩ : Patch).read φ)
    {W : Window} {ρ : Test W} (hρ : ∫ z, ρ z = 1) {f : X → ℂ → ℂ} (hf : ∀ x, Conf (f x) W (V x))
    (hfm : ∀ z ∈ points W, Measurable fun x => f x z) (hpin : ∀ x, chg γ W (f x) (H x) ρ = 0) :
    Measurable fun x => (⟨V x, H x⟩ : Patch) := by
  obtain ⟨T, hT⟩ := exists_units
  have hW : (points W).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : ∀ z, ρ z = 0 := fun z => S03F1.test_off ρ (by rw [h]; exact notMem_empty z)
    simp [this] at hρ
  refine S05M6.meas_cover (A := fun s : Finset ℕ => {x | tsupport (T s) ⊆ points (V x) ∧ ∫ z, T s z = 1})
    (fun s => (meas_sub_win hV (T s)).inter (MeasurableSet.const _)) (fun x => ?_) fun s => ?_
  · obtain ⟨z, hz⟩ := hW
    exact hT (V x) ⟨_, (hf x).maps hz⟩
  · by_cases hs : ∫ z, T s z = 1
    · exact pinned_aux γ (X := {x | tsupport (T s) ⊆ points (V x) ∧ ∫ z, T s z = 1}) (V := fun x => V x) (hV.comp measurable_subtype_coe)
        (fun φ hφ => (h0 φ hφ).comp measurable_subtype_coe) (fun x => x.2.1) hs hρ (f := fun x => f x) (fun x => hf x)
        (fun z hz => (hfm z hz).comp measurable_subtype_coe) fun x => hpin x
    · exact (fun B _ => by
        have : IsEmpty {x | tsupport (T s) ⊆ points (V x) ∧ ∫ z, T s z = 1} := ⟨fun x => hs x.2.2⟩
        rw [Set.eq_empty_of_isEmpty (_ ⁻¹' B)]; exact MeasurableSet.empty)

end

/-! ## The exploration -/

variable {D : Anc6.Frame} {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {R : Run D Ω} {γ : ℝ}

theorem pin_aux (G : R.Geom) (hc : ∀ ω s t, s ≤ t → R.field s ω = chg γ D.win (R.map s t ω) (R.field t ω)) {ρ : Test D.win}
    (hρ : ∫ z, ρ z = 1) (hpin : ∀ ω, R.field 0 ω ρ = 0) (t : ℝ≥0) (h1 : R.info t ≤ m)
    (h2 : ∀ φ : PlaneTest, ∫ z, φ z = 0 → Measurable[m] fun ω => (seenPatch D (R.chart t) (R.field t) ω).read φ) :
    MeasurableSpace.comap (seenPatch D (R.chart t) (R.field t)) inferInstance ≤ trace m {ω | R.Active t ω} := by
  refine comap_le_trace ?_
  have hv : @Measurable _ _ (MeasurableSpace.comap (Subtype.val : {ω | R.Active t ω} → Ω) m) m Subtype.val := comap_measurable _
  refine @meas_pinned {ω | R.Active t ω} (MeasurableSpace.comap Subtype.val m) γ (fun x => exterior D (R.chart t x)) ?_
    (fun x => restrictField (exterior D (R.chart t x)) (R.field t x)) (fun φ hφ => (h2 φ hφ).comp hv) D.win ρ hρ (fun x => R.map 0 t x)
    (fun x => ⟨(G.conf x 0 t zero_le).diff, (G.conf x 0 t zero_le).inj, map_zero G x.2⟩)
    (fun z hz => ((meas_map_at G zero_le hz).mono h1 le_rfl).comp hv) fun x => ?_
  · refine (congrArg (@Measurable _ _ (MeasurableSpace.comap Subtype.val m) _) (funext fun x => ?_)).mp
      (((meas_recWin G t).mono h1 le_rfl).comp hv)
    exact ite_eq_left x.2
  · rw [← read_back G hc zero_le le_rfl (map_zero G x.2), rest_self]; exact hpin x

/-- On the event that `t` is in an open gap, the observed field is known from the geometry and the observed field modulo constants. -/
theorem known_pin (G : R.Geom) (hc : ∀ ω s t, s ≤ t → R.field s ω = chg γ D.win (R.map s t ω) (R.field t ω)) {ρ : Test D.win}
    (hρ : ∫ z, ρ z = 1) (hpin : ∀ ω, R.field 0 ω ρ = 0) (t : ℝ≥0) (P : Measure Ω) (A : Set Ω)
    (hA : MeasurableSet[seen (R.info t) D (R.chart t) (R.field t)] A) :
    Known P (seenMod (R.info t) D (R.chart t) (R.field t)) (A ∩ {ω | R.Active t ω}) := by
  have h1 : R.info t ≤ seenMod (R.info t) D (R.chart t) (R.field t) := le_sup_left
  have h2 := pin_aux G hc hρ hpin t h1 fun φ hφ => Measurable.mono (comap_measurable _)
    ((le_iSup (fun φ : {φ : PlaneTest // ∫ z, φ z = 0} =>
      MeasurableSpace.comap (fun ω => (seenPatch D (R.chart t) (R.field t) ω).read φ.1) inferInstance) ⟨φ, hφ⟩).trans le_sup_right) le_rfl
  obtain ⟨A', hA', e⟩ := mem_trace (sup_le (h1.trans le_trace) h2 A hA)
  exact ⟨A' ∩ {ω | R.Active t ω}, hA'.inter (h1 _ (meas_active G t)), ae_of_all _ fun ω => by rw [e]⟩

end MoT.S08H
