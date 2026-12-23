import IGBlueprint.Lib.N48_3FinCelSlc
import IGBlueprint.Lib.N36_2FinWidGiv
import IGBlueprint.Lib.N60_4FinCvr
import IGBlueprint.Lib.N47_2FinLawKer

/-!
# Node 48.3, the last clause: all points `w`

`pick`: from a dense sequence of labels `w n` with `Chd K G ℓ (w n)` to `Chd K G ℓ w` for each `w`. The index is the least `n` such that `w n` is in the
component of `w`; it is a measurable function of the piece, because `{c | w' ∈ c.offCell w}` is open.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical ENNReal

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_2Fin

attribute [-instance] IGBlueprint.curveTopology

theorem half_open : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H

/-- The curves for which `w'` is in the component of `w`. -/
def Vv (w w' : ℂ) : Set Curve := {c | pt w' ∈ c.offCell w}

theorem vv_open {w w' : ℂ} : IsOpen (Vv w w') := by
  have key : Vv w w' = ⋃ (S : Set Sph) (_ : IsClosed S ∧ IsPreconnected S ∧ S ⊆ half ∧ pt w ∈ S ∧ pt w' ∈ S), {c : Curve | Disjoint c.trace S} := by
    ext c
    simp only [mem_iUnion, exists_prop]
    constructor
    · intro h
      have h0 : pt w ∈ half \ c.trace := by
        by_contra h0
        have h1 : pt w' ∈ connectedComponentIn (half \ c.trace) (pt w) := h
        rw [connectedComponentIn_eq_empty h0] at h1; exact h1
      have ho : IsOpen (half \ c.trace) := half_open.sdiff (N19_2.isCompact_trace c).isClosed
      set V := connectedComponentIn (half \ c.trace) (pt w) with hV
      have hVs : V ⊆ half \ c.trace := connectedComponentIn_subset _ _
      have hV0 : IsOpen V := ho.connectedComponentIn
      have hP : IsPathConnected (pt ⁻¹' V) := by
        refine (hV0.preimage OnePoint.continuous_coe).isConnected_iff_isPathConnected.1 ⟨⟨w, mem_connectedComponentIn h0⟩, ?_⟩
        exact isPreconnected_connectedComponentIn.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenEmbedding_coe.isOpenMap
          fun p hp => by obtain ⟨v, -, e⟩ := (hVs hp).1; exact ⟨v, e⟩
      obtain ⟨γ, hγ⟩ := hP.joinedIn w (mem_connectedComponentIn h0) w' h
      have hc : Continuous fun t => pt (γ t) := OnePoint.continuous_coe.comp γ.continuous
      refine ⟨range fun t => pt (γ t), ⟨(isCompact_range hc).isClosed, isPreconnected_range hc, ?_, ⟨0, congrArg _ γ.source⟩, ⟨1, congrArg _ γ.target⟩⟩, ?_⟩
      · rintro _ ⟨t, rfl⟩; exact (hVs (hγ t)).1
      · refine disjoint_right.2 ?_
        rintro _ ⟨t, rfl⟩; exact (hVs (hγ t)).2
    · rintro ⟨S, ⟨-, h2, h3, h4, h5⟩, h6⟩
      have h7 : S ⊆ half \ c.trace := fun p hp => ⟨h3 hp, disjoint_right.1 h6 hp⟩
      exact h2.subset_connectedComponentIn h4 h7 h5
  rw [key]
  exact isOpen_iUnion fun S => isOpen_iUnion fun h => N10_3Fin.isOpen_miss h.1

/-- The component is the same, and so is the condition. -/
theorem vv_eq {w w' : ℂ} {c : Curve} (h : c ∈ Vv w w') : c.offCell w' = c.offCell w ∧ pt w ∈ half \ c.trace ∧ pt w' ∈ half \ c.trace :=
  ⟨(connectedComponentIn_eq h).symm, by
    by_contra h0
    have h1 : pt w' ∈ connectedComponentIn (half \ c.trace) (pt w) := h
    rw [connectedComponentIn_eq_empty h0] at h1; exact h1, connectedComponentIn_subset _ _ h⟩

theorem vv_det {w w' : ℂ} {c : Curve} (h : c ∈ Vv w w') : c.detachedAt w' ↔ c.detachedAt w := by
  obtain ⟨h1, h2, h3⟩ := vv_eq h
  unfold Curve.detachedAt
  rw [h1]; exact ⟨fun h => ⟨h2, h.2⟩, fun h => ⟨h3, h.2⟩⟩

variable {W : ℕ → ℂ} {w : ℂ}

/-- A dense sequence meets the component. -/
theorem vv_some (hW : H ⊆ closure (range W)) {c : Curve} (h : pt w ∈ half \ c.trace) : ∃ n, c ∈ Vv w (W n) := by
  have ho : IsOpen (c.offCell w) := (half_open.sdiff (N19_2.isCompact_trace c).isClosed).connectedComponentIn
  obtain ⟨v, hv, e⟩ : pt w ∈ half := h.1
  have h1 : IsOpen (pt ⁻¹' c.offCell w) := ho.preimage OnePoint.continuous_coe
  have h2 : v ∈ pt ⁻¹' c.offCell w := by show pt v ∈ c.offCell w; rw [e]; exact mem_connectedComponentIn h
  obtain ⟨_, h3, ⟨n, rfl⟩⟩ := mem_closure_iff.1 (hW hv) _ h1 h2
  exact ⟨n, h3⟩

/-- The least index. -/
theorem nn_ex (W : ℕ → ℂ) (w : ℂ) (c : Curve) : ∃ n, c ∈ Vv w (W n) ∨ ∀ k, c ∉ Vv w (W k) := by
  by_cases h : ∃ n, c ∈ Vv w (W n)
  · obtain ⟨n, h⟩ := h; exact ⟨n, .inl h⟩
  · exact ⟨0, .inr (not_exists.1 h)⟩

def Nn (W : ℕ → ℂ) (w : ℂ) (c : Curve) : ℕ := Nat.find (nn_ex W w c)

theorem nn_meas : Measurable (Nn W w) := by
  refine measurable_find (nn_ex W w) fun k => ?_
  have h1 : MeasurableSet (⋂ j, (Vv w (W j))ᶜ) := MeasurableSet.iInter fun j => vv_open.measurableSet.compl
  have h2 := (vv_open (w := w) (w' := W k)).measurableSet.union h1
  have e : {c | c ∈ Vv w (W k) ∨ ∀ k, c ∉ Vv w (W k)} = Vv w (W k) ∪ ⋂ j, (Vv w (W j))ᶜ := by
    ext c; exact or_congr Iff.rfl (mem_iInter (s := fun j => (Vv w (W j))ᶜ)).symm
  exact e ▸ h2

theorem nn_spec {c : Curve} (h : ∃ n, c ∈ Vv w (W n)) : c ∈ Vv w (W (Nn W w c)) :=
  (Nat.find_spec (nn_ex W w c)).resolve_right fun h1 => by obtain ⟨n, h2⟩ := h; exact h1 n h2

/-- A function with an index. -/
theorem meas_idx {T : Type} [MeasurableSpace T] {f : ℕ → Curve → T} (hf : ∀ n, Measurable (f n)) : Measurable fun c => f (Nn W w c) c :=
  (measurable_from_prod_countable_right (f := fun p : ℕ × Curve => f p.1 p.2) hf).comp (nn_meas.prodMk measurable_id)

variable {K : ℝ} {G : HGraph} {ℓ : ℂ}

theorem ap_meas (hG : Measurable G) : Measurable (Ap K G ℓ) := by
  exact (N37_3.measurable_through isClosed_singleton).comp (N48_1Fin.meas_pairG hG)

/-- **The last clause at each point.** -/
theorem pick (hG : Measurable G) (hW : H ⊆ closure (range W)) (h : ∀ n, Chd K G ℓ (W n)) : Chd K G ℓ w := by
  have : IsProbabilityMeasure (JJ K) := N7_1F.isProb_word K _
  have : IsProbabilityMeasure (Word.bare.field K) := N7_1F.isProb_word K _
  choose f α hf hα hD hL hC using h
  have hA := ap_meas (K := K) (ℓ := ℓ) hG
  let f' : Curve → SphereMap := fun c => f (Nn W w c) c
  let α' : Curve → ℂ → ℝ := fun c => α (Nn W w c) c
  let D := {g | (Ap K G ℓ g).detachedAt w}
  let Cn : ℕ → Set Curve := fun n => {c | Nn W w c = n} ∩ Vv w (W n)
  have hCn : ∀ n, MeasurableSet (Cn n) := fun n => (nn_meas (measurableSet_singleton n)).inter vv_open.measurableSet
  have cov : ∀ g ∈ D, Ap K G ℓ g ∈ Cn (Nn W w (Ap K G ℓ g)) := fun g hg => ⟨rfl, nn_spec (vv_some hW hg.1)⟩
  have e1 : ∀ n, D ∩ Ap K G ℓ ⁻¹' Cn n = {g | (Ap K G ℓ g).detachedAt (W n)} ∩ Ap K G ℓ ⁻¹' Cn n := fun n => Set.ext fun g =>
    ⟨fun h => ⟨(vv_det h.2.2).2 h.1, h.2⟩, fun h => ⟨(vv_det h.2.2).1 h.1, h.2⟩⟩
  have hDm : NullMeasurableSet D (JJ K) := by
    have : D = ⋃ n, {g | (Ap K G ℓ g).detachedAt (W n)} ∩ Ap K G ℓ ⁻¹' Cn n := by
      simp_rw [← e1, ← inter_iUnion]
      exact (inter_eq_left.2 fun g hg => mem_iUnion.2 ⟨_, cov g hg⟩).symm
    rw [this]
    exact NullMeasurableSet.iUnion fun n => (hD n).inter (hA (hCn n)).nullMeasurableSet
  refine ⟨f', α', meas_idx hf, meas_idx hα, hDm, ?_, ?_⟩
  · refine N36_2Fin.given_cover (E := fun n => Ap K G ℓ ⁻¹' Cn n) (A := fun n => Prod.fst ⁻¹' Cn n) (fun n => measurable_fst (hCn n))
      (fun n => (hA (hCn n)).nullMeasurableSet) (fun n => ae_of_all _ fun g => Iff.rfl) ((ae_restrict_mem₀ hDm).mono fun g hg => ⟨_, cov g hg⟩) fun n => ?_
    have h1 := N37_3Kl.given_restrictK (hL n) (A₀ := Prod.fst ⁻¹' Cn n) (measurable_fst (hCn n)) (E := Ap K G ℓ ⁻¹' Cn n)
      (hA (hCn n)).nullMeasurableSet (ae_of_all _ fun g => Iff.rfl)
    have e2 : ((JJ K).restrict D).restrict (Ap K G ℓ ⁻¹' Cn n) = ((JJ K).restrict {g | (Ap K G ℓ g).detachedAt (W n)}).restrict (Ap K G ℓ ⁻¹' Cn n) := by
      rw [Measure.restrict_restrict (hA (hCn n)), Measure.restrict_restrict (hA (hCn n)), inter_comm, e1 n, inter_comm]
    show Given (((JJ K).restrict D).restrict (Ap K G ℓ ⁻¹' Cn n)) _ _ _
    rw [e2]
    refine RMk.given_congr h1 ?_ ?_
    · filter_upwards [ae_restrict_mem (hA (hCn n))] with g hg
      show (_, Pw K G ℓ (W n) g) = (_, Pw K G ℓ w g)
      unfold Pw
      rw [(vv_eq hg.2).1]
    · filter_upwards [ae_restrict_mem (hA (hCn n))] with g hg
      have hg1 : Nn W w (Ap K G ℓ g) = n := hg.1
      show coordField _ _ _ _ _ = coordField hWin (localCoord (f (Nn W w _) _)) (α (Nn W w _) _) _ _
      rw [hg1]
  · filter_upwards [ae_all_iff.2 hC] with g h1 h2
    have h3 := cov g h2
    have h4 := h1 _ ((vv_det h3.2).2 h2)
    rw [(vv_eq h3.2).1] at h4
    exact h4

end IGBlueprint.Lib.N48_3Fin
