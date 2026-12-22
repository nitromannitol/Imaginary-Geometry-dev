import IGBlueprint.Lib.N39_4FinSuz
import IGBlueprint.Lib.N39_4FinSep
import IGBlueprint.Lib.N39_2FinTop
import IGBlueprint.Lib.N39_1

/-!
# Node 39.4: many rings

`cross`: a continuum from `z` to a small disc crosses the rings. `hole_cap`: the obstacle in the coordinate of the ring.
`ent_core`: with `N` disjoint rings between the disc and `z`, all but a bounded number have an obstacle of small capacity; there the
trials are successful with a positive chance, and by `sepStep` it is exponentially unlikely that all of them fail.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (cw sd)
open IGBlueprint.Lib.N39_3Fin (Dual adm_bdd)

variable {U : Window} {x z : ℂ} {r θ : ℝ}

theorem cross {K : Set ℂ} (hK : IsConnected K) (hz : z ∈ K) {ρ : ℝ} (hd : ¬ Disjoint K (closedBall x ρ)) {s : ℝ} (h1 : ρ ≤ s) (h2 : s ≤ ‖z - x‖) :
    ∃ v ∈ K, ‖v - x‖ = s := by
  obtain ⟨u, huK, hu⟩ := not_disjoint_iff.1 hd
  rw [mem_closedBall, dist_eq_norm] at hu
  have h3 := hK.isPreconnected.intermediate_value huK hz (f := fun v => ‖v - x‖) (by fun_prop)
  exact h3 ⟨hu.trans h1, h2⟩

theorem hole_cap {A O : RingDomain} (h : A.fits O) (hr : 0 < r) :
    capacity O.base (hole A x r U) ≤ capacity (O.atScale x r) ((points U)ᶜ ∩ closure (points (A.atScale x r))) := by
  have hc : Continuous (aff x r) := by unfold aff; fun_prop
  have h1 : closure (points (A.atScale x r)) ⊆ points (O.atScale x r) := by
    have h2 : closure (points (A.atScale x r)) ⊆ {v | r * A.lo ≤ ‖v - x‖ ∧ ‖v - x‖ ≤ r * A.hi} := by
      refine closure_minimal (fun v hv => ⟨(mem_scale.1 hv).1.le, (mem_scale.1 hv).2.le⟩) ?_
      have hn : Continuous fun v : ℂ => ‖v - x‖ := by fun_prop
      exact (isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const)
    exact fun v hv => mem_scale.2 ⟨(mul_lt_mul_of_pos_left h.2.2.1 hr).trans_le (h2 hv).1, (h2 hv).2.trans_lt (mul_lt_mul_of_pos_left h.2.2.2 hr)⟩
  have hK : IsCompact ((points U)ᶜ ∩ closure (points (A.atScale x r))) := (ring_bdd A).isCompact_closure.inter_left U.isOpen.isClosed_compl
  have h3 := cap_aff (x := x) hr hK fun v hv => h1 hv.2
  rw [zoom_ring hr] at h3
  refine (capacity_mono (K' := {w | aff x r w ∈ (points U)ᶜ ∩ closure (points (A.atScale x r))}) ?_ (fun w hw => ?_) fun w hw => ⟨hw.1, ?_⟩).trans h3
  · have h4 : IsCompact ((fun v => (v - x) / r) '' ((points U)ᶜ ∩ closure (points (A.atScale x r)))) := hK.image (by fun_prop)
    refine h4.of_isClosed_subset (hK.isClosed.preimage hc) fun w hw => ⟨_, hw, ?_⟩
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    unfold aff; field_simp; ring
  · rw [← zoom_ring (x := x) hr O]; exact mem_zoom.2 (h1 hw.2)
  · have h5 : MapsTo (aff x r) (points A.base) (points (A.atScale x r)) := fun w hw => mem_zoom.1 (by rw [zoom_ring hr]; exact hw)
    exact h5.closure hc hw.2

theorem ent_core (θ : ℝ) : ∃ a b C₁ δ C q : ℝ, 1 < a ∧ a < b ∧ 0 < C₁ ∧ 0 < δ ∧ 0 < C ∧ 0 < q ∧ q < 1 ∧
    ∀ U : Window, Bornology.IsBounded (points U) → properMean U 0 → ∀ z ∈ points U, ∀ (x : ℂ) (M ρ : ℝ) (N : ℕ) (r : Fin N → ℝ),
      (∀ j, 0 < r j ∧ ρ ≤ r j ∧ r j * b ≤ ‖z - x‖) → (∀ i j, i < j → r i * b ≤ r j * a) →
      ∃ N' : ℕ, N - C₁ * M / δ ≤ N' ∧
        gffLaw U 0 {h | ∃ K, Seen θ U z h K ∧ capacity U K ≤ M ∧ ¬ Disjoint K (closedBall x ρ)} ≤ ENNReal.ofReal (C * q ^ N') := by
  obtain ⟨d, hd, hone⟩ := N39_2Fin.n39_2 θ
  obtain ⟨hVA, hAO, hO1, -⟩ := id hd
  obtain ⟨δ, hδ, hst⟩ := N39_3Fin.n39_3 θ d hd hone
  obtain ⟨L, hL, hsep⟩ := sepStep d.V d.A hVA (sd 2).r N39_2Fin.r_pos
  obtain ⟨p, hp, hpt⟩ := hst L hL
  obtain ⟨C, q, hC, hq, hq1, hmain⟩ := hsep (min p 1) (lt_min hp one_pos) (min_le_right _ _)
  have hO0 : 0 < d.O.lo := hAO.2.1.1
  obtain ⟨C₁, hC₁, hring⟩ := N39_1.ring_bound hO0 hAO.2.2.1 hAO.1.2 hAO.2.2.2
  refine ⟨d.O.lo, d.O.hi, C₁, δ, C, q, hO1, hAO.2.1.2, hC₁, hδ, hC, hq, hq1, ?_⟩
  intro U hb hU z hz x M ρ N r hr hsepr
  set S : Set (Fld U) := {h | ∃ K, Seen θ U z h K ∧ capacity U K ≤ M ∧ ¬ Disjoint K (closedBall x ρ)} with hS
  have hprob := N39_3Fin.prob_zero (adm_bdd hb)
  by_cases h0 : gffLaw U 0 S = 0
  · exact ⟨⌈(N : ℝ) - C₁ * M / δ⌉₊, Nat.le_ceil _, by rw [h0]; exact zero_le⟩
  -- one continuum
  obtain ⟨K, hKc, hKn, hzK, hKU, hKM, hKd⟩ : ∃ K, IsCompact K ∧ IsConnected K ∧ z ∈ K ∧ K ⊆ points U ∧ capacity U K ≤ M ∧
      ¬ Disjoint K (closedBall x ρ) := by
    by_contra hcon
    refine h0 (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [factStep θ U 0 hU z hz] with h h1 ⟨K, h2, h3, h4⟩
    obtain ⟨h5, h6, h7, h8⟩ := h1 K h2
    exact hcon ⟨K, h5, h6, h7, h8, h3, h4⟩
  have hlo : ∀ j, r j < r j * d.O.lo := fun j => by have := (hr j).1; nlinarith
  have hcr : ∀ j, ∀ s ∈ Ioo (r j * d.O.lo) (r j * d.O.hi), ∃ v ∈ K, ‖v - x‖ = s := fun j s hs =>
    cross hKn hzK hKd (((hr j).2.1.trans (hlo j).le).trans hs.1.le) (hs.2.le.trans (hr j).2.2)
  have hdj : ∀ i j, i < j → Disjoint (points (d.O.atScale x (r i))) (points (d.O.atScale x (r j))) := fun i j hij => by
    rw [disjoint_left]
    intro v h1 h2
    have h3 := (mem_scale.1 h1).2
    have h4 := (mem_scale.1 h2).1
    linarith [hsepr i j hij]
  have hdis : Pairwise fun i j => Disjoint (points (d.O.atScale x (r i))) (points (d.O.atScale x (r j))) := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdj i j h
    · exact (hdj j i h).symm
  have hsum := hring U x K hKc hKU N r (fun j => ⟨(hr j).1, hcr j⟩) hdis
  -- the good rings
  let J : Finset (Fin N) := Finset.univ.filter fun j => capacity d.O.base (hole d.A x (r j) U) < δ
  have hcard : (N : ℝ) - C₁ * M / δ ≤ J.card := by
    have h1 : ((Jᶜ : Finset (Fin N)).card : ℝ) * δ ≤ C₁ * M := by
      calc ((Jᶜ : Finset (Fin N)).card : ℝ) * δ = ∑ _j ∈ Jᶜ, δ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Jᶜ, capacity (d.O.atScale x (r j)) ((points U)ᶜ ∩ closure (points (d.A.atScale x (r j)))) := Finset.sum_le_sum fun j hj => by
            have h2 : ¬ capacity d.O.base (hole d.A x (r j) U) < δ := fun h => Finset.mem_compl.1 hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
            exact (not_lt.1 h2).trans (hole_cap hAO (hr j).1)
        _ ≤ ∑ j, capacity (d.O.atScale x (r j)) ((points U)ᶜ ∩ closure (points (d.A.atScale x (r j)))) :=
            Finset.sum_le_univ_sum_of_nonneg fun j => N39_1Thin.capacity_nonneg _ _
        _ ≤ C₁ * capacity U K := hsum
        _ ≤ _ := mul_le_mul_of_nonneg_left hKM hC₁.le
    have h2 : ((Jᶜ : Finset (Fin N)).card : ℝ) + J.card = N := by
      have := Finset.card_compl_add_card J
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h3 : ((Jᶜ : Finset (Fin N)).card : ℝ) ≤ C₁ * M / δ := by rwa [le_div_iff₀ hδ]
    linarith
  refine ⟨J.card, hcard, ?_⟩
  let e := J.equivFin.symm
  let r' : Fin J.card → ℝ := fun j => r (e j)
  have hr' : ∀ j, 0 < r' j := fun j => (hr _).1
  have hAOr : ∀ j, points (d.A.atScale x (r j)) ⊆ points (d.O.atScale x (r j)) := fun j => ring_le hAO (hr j).1
  let F : ∀ j, Fld (d.A.atScale x (r' j) ⊓ U) → ℝ≥0∞ := fun j => Fs d x (r' j) (d.V.atScale x (r' j) ⊓ U) (d.A.atScale x (r' j) ⊓ U)
  have hVA' : ∀ j, d.V.atScale x (r' j) ⊓ U ≤ d.A.atScale x (r' j) ⊓ U := fun j => inf_le_inf_right U (ring_le hVA (hr' j))
  have hfin := hmain U hb ⟨z, hz⟩ x J.card r' hr' (fun i j hij => (hdis fun h => hij (e.injective (Subtype.ext h))).mono (hAOr _) (hAOr _))
    (fun j => by
      have h1 := (hr' j)
      have hm : r' j * d.A.lo < r' j * d.A.hi := mul_lt_mul_of_pos_left hAO.1.2 h1
      have h2 : r' j * d.O.lo < r' j * d.A.lo := mul_lt_mul_of_pos_left hAO.2.2.1 h1
      have h3 : r' j * d.A.hi < r' j * d.O.hi := mul_lt_mul_of_pos_left hAO.2.2.2 h1
      obtain ⟨v, hv, hvs⟩ := hcr (e j) ((r' j * d.A.lo + r' j * d.A.hi) / 2) ⟨show r' j * d.O.lo < _ by linarith, show _ < r' j * d.O.hi by linarith⟩
      exact ⟨v, mem_scale.2 ⟨by rw [hvs]; linarith, by rw [hvs]; linarith⟩, hKU hv⟩)
    F (fun j => fs_meas hd (hr' j) (hVA' j)) (fun j h => fs_one hd h) (fun j h h' n hh => fs_inv (hr' j) h h' n hh) (fun j f hf => by
      refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (fs_low hd (hr' j) hf fun g hg => ?_)
      exact hpt _ inter_subset_right (hole_compact d.A) (Finset.mem_filter.1 (e j).2).2 g hg.1 hg.2)
  refine le_trans ?_ hfin
  -- no success on the event
  have hz0 : ∀ᵐ h ∂(gffLaw U 0).restrict S, ∀ j, F j (restrictField (d.A.atScale x (r' j) ⊓ U) h) = 0 := ae_all_iff.2 fun j => by
    refine fs_zero hb hU hd hz (hr' j) ?_ fun h ⟨K, h1, _, h3⟩ => ⟨K, h1, fun h4 => h3 (h4.mono_right (closedBall_subset_closedBall (hr (e j)).2.1))⟩
    have h1 : r' j * d.V.hi < r' j * d.O.hi := mul_lt_mul_of_pos_left (hVA.2.2.2.trans hAO.2.2.2) (hr' j)
    exact h1.trans_le (hr (e j)).2.2
  calc gffLaw U 0 S = lintegral ((gffLaw U 0).restrict S) (fun _ => 1) := by rw [lintegral_one, Measure.restrict_apply_univ]
    _ = ∫⁻ h in S, ∏ j, (1 - F j (restrictField (d.A.atScale x (r' j) ⊓ U) h)) ∂gffLaw U 0 := by
        refine lintegral_congr_ae ?_
        filter_upwards [hz0] with h h1
        simp [h1]
    _ ≤ _ := setLIntegral_le_lintegral _ _

end IGBlueprint.Lib.N39_4Fin
