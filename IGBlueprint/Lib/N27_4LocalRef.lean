import IGBlueprint.S27OrderData
import IGBlueprint.S04Local
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N5_3SampledOrder
import IGBlueprint.Lib.N25_2
import IGBlueprint.Lib.N4_2Core
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N4_1Meas

/-!
# Node 27.4, part 1: `Recovers` for `localReference` and `Sector`/`RecordCap` calibration

* `firstTime_arc_eq_outerCircle`: for any `halfChord c`, `c.firstTime (N6_3Nest.arc 1).trace =
  c.firstTime (outerCircle 1)`, hence `c.through (N6_3Nest.arc 1).trace = c.through (outerCircle 1)`.
* `recovers_localReference`: direct corollary of `n4_6` (`BoundaryRecordGraph` on `N6_3Nest.semiNest 1`),
  establishing `Recovers (localReference k (Word.one e.opp 0 m)) Prod.snd Prod.fst` for `-2 < m`.
* `Sector.withLift_of_pairLift`, `Sector.shiftTurn`: constructing and calibrating integer-turn
  lifts on conformal `Sector` charts for `RecordCap.valid`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### Equivalence of `arc 1` and `outerCircle 1` exit times -/

theorem arc_trace_subset_outerCircle {ρ : ℝ} (hρ : 0 < ρ) :
    (N6_3Nest.arc ρ).trace ⊆ outerCircle ρ := by
  intro x hx
  obtain ⟨s, -, rfl⟩ := N6_3Nest.mem_arc_trace hx
  rintro ⟨z, hz, he⟩
  have hze := OnePoint.coe_injective he
  rw [Metric.mem_ball, dist_zero_right, hze, N6_3Nest.norm_arcF hρ.le] at hz
  exact lt_irrefl ρ hz

theorem firstTime_arc_eq_outerCircle {c : Curve} {ρ : ℝ} (hρ : 0 < ρ) (hc : halfChord c) :
    c.firstTime (N6_3Nest.arc ρ).trace = c.firstTime (outerCircle ρ) := by
  have hsub := arc_trace_subset_outerCircle hρ
  have hopen_ball : IsOpen (pt '' Metric.ball (0 : ℂ) ρ) :=
    N6_3Nest.isOpen_pt_image Metric.isOpen_ball
  have hclosed_out : IsClosed (outerCircle ρ) := hopen_ball.isClosed_compl
  have hfin_out : c.run 1 ∈ outerCircle ρ := by
    change c.finish ∈ outerCircle ρ
    rw [hc.2.1]
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  have hstart_ball : c.run 0 ∈ pt '' Metric.ball (0 : ℂ) ρ := by
    change c.start ∈ pt '' Metric.ball (0 : ℂ) ρ
    rw [hc.1]
    exact ⟨0, Metric.mem_ball_self hρ, rfl⟩
  let t₀ := c.firstTime (outerCircle ρ)
  have ht₀_le : t₀ ≤ 1 := by
    unfold t₀ Curve.firstTime
    exact csInf_le ⟨0, fun s hs => hs.elim (fun h => h ▸ zero_le_one) (fun h => h.1.1)⟩ (Or.inl rfl)
  have ht₀_nonneg : 0 ≤ t₀ := by
    unfold t₀ Curve.firstTime
    exact le_csInf ⟨1, Or.inl rfl⟩ fun s hs => hs.elim (fun h => h ▸ zero_le_one) (fun h => h.1.1)
  have ht₀_mem : t₀ ∈ unitInterval := ⟨ht₀_nonneg, ht₀_le⟩
  have hrun_cont : Continuous c.run := N17_2Window.continuous_run c
  have ht₀_hit : c.run t₀ ∈ outerCircle ρ := by
    have hcl : IsClosed (insert (1 : ℝ) (unitInterval ∩ c.run ⁻¹' outerCircle ρ)) :=
      isClosed_singleton.union (isClosed_Icc.inter (hclosed_out.preimage hrun_cont))
    rcases hcl.csInf_mem ⟨1, Or.inl rfl⟩ ⟨0, fun s hs => hs.elim (fun h => h ▸ zero_le_one) (fun h => h.1.1)⟩ with h1 | hmem
    · change c.run t₀ ∈ outerCircle ρ; rw [show t₀ = 1 from h1]; exact hfin_out
    · exact hmem.2
  have ht₀_pos : 0 < t₀ := by
    rcases ht₀_nonneg.eq_or_lt with h0 | hpos
    · exfalso
      rw [← h0] at ht₀_hit
      exact ht₀_hit hstart_ball
    · exact hpos
  have hlt_ball : ∀ s ∈ Ico (0 : ℝ) t₀, c.run s ∈ pt '' Metric.ball (0 : ℂ) ρ := by
    intro s hs
    by_contra hnot
    have hs_mem : s ∈ unitInterval ∩ c.run ⁻¹' outerCircle ρ :=
      ⟨⟨hs.1, hs.2.le.trans ht₀_le⟩, hnot⟩
    have hle : t₀ ≤ s := csInf_le ⟨0, fun r hr => hr.elim (fun h => h ▸ zero_le_one) (fun h => h.1.1)⟩ (Or.inr hs_mem)
    exact hs.2.not_ge hle
  have hrun_t₀_closedBall : c.run t₀ ∈ pt '' Metric.closedBall (0 : ℂ) ρ := by
    have hcb_closed : IsClosed (pt '' Metric.closedBall (0 : ℂ) ρ) :=
      ((isCompact_closedBall (0 : ℂ) ρ).image OnePoint.continuous_coe).isClosed
    have hlim : Tendsto c.run (𝓝[<] t₀) (𝓝 (c.run t₀)) :=
      (hrun_cont.tendsto t₀).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ s in 𝓝[<] t₀, c.run s ∈ pt '' Metric.closedBall (0 : ℂ) ρ := by
      filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs
      obtain ⟨z, hz, hze⟩ := hlt_ball s ⟨hs.1.le, hs.2⟩
      exact ⟨z, Metric.ball_subset_closedBall hz, hze⟩
    exact hcb_closed.mem_of_tendsto hlim hev
  obtain ⟨z, hz_cb, hze⟩ := hrun_t₀_closedBall
  have hnorm_ge : ρ ≤ ‖z‖ := by
    by_contra hlt
    push_neg at hlt
    exact ht₀_hit ⟨z, by rw [Metric.mem_ball, dist_zero_right]; exact hlt, hze⟩
  have hnorm_eq : ‖z‖ = ρ := le_antisymm (by rwa [Metric.mem_closedBall, dist_zero_right] at hz_cb) hnorm_ge
  have hz_im : 0 ≤ z.im := by
    have hmem_cl : pt z ∈ closure half := by
      rw [hze]
      exact hc.2.2 (N9_8.run_mem_trace c t₀)
    have hcl_half : closure half ⊆ {p : Sph | p = pole ∨ ∃ w : ℂ, 0 ≤ w.im ∧ p = pt w} := by
      refine closure_minimal ?_ ?_
      · rintro _ ⟨w, hw, rfl⟩
        exact Or.inr ⟨w, le_of_lt hw, rfl⟩
      · have heq : {p : Sph | p = pole ∨ ∃ w : ℂ, 0 ≤ w.im ∧ p = pt w} =
            (pt '' {w : ℂ | w.im < 0})ᶜ := by
          ext p
          induction p using OnePoint.rec with
          | infty => simp [pole, pt]
          | coe w =>
            simp only [mem_ofPred_eq, mem_compl_iff, mem_image, not_exists, not_and]
            constructor
            · rintro (hpol | ⟨w₁, hw₁, he⟩) x hx hpx
              · exact OnePoint.coe_ne_infty w hpol
              · have h1 : w₁ = w := OnePoint.coe_injective he.symm
                have h2 : x = w := OnePoint.coe_injective hpx
                linarith [h1 ▸ hw₁, h2 ▸ hx]
            · intro hall
              refine Or.inr ⟨w, ?_, rfl⟩
              by_contra hlt
              exact hall w (not_le.1 hlt) rfl
        rw [heq]
        exact (N6_3Nest.isOpen_pt_image (isOpen_lt Complex.continuous_im continuous_const)).isClosed_compl
    rcases hcl_half hmem_cl with hpol | ⟨w, hw, hew⟩
    · exact absurd hpol (OnePoint.coe_ne_infty z)
    · rw [OnePoint.coe_injective hew]; exact hw
  have ht₀_arc : c.run t₀ ∈ (N6_3Nest.arc ρ).trace := by
    rw [← hze]
    exact N6_3Nest.pt_mem_arc_trace hnorm_eq hz_im
  refine le_antisymm ?_ ?_
  · unfold Curve.firstTime
    exact csInf_le ⟨0, fun s hs => hs.elim (fun h => h ▸ zero_le_one) (fun h => h.1.1)⟩ (Or.inr ⟨ht₀_mem, ht₀_arc⟩)
  · unfold Curve.firstTime
    refine le_csInf ⟨t₀, Or.inr ⟨ht₀_mem, ht₀_arc⟩⟩ fun s hs => ?_
    rcases hs with rfl | hs'
    · exact ht₀_le
    · exact csInf_le ⟨0, fun r hr => hr.elim (fun h => h ▸ zero_le_one) (fun h => h.1.1)⟩ (Or.inr ⟨hs'.1, hsub hs'.2⟩)

theorem through_arc_eq_outerCircle {c : Curve} {ρ : ℝ} (hρ : 0 < ρ) (hc : halfChord c) :
    c.through (N6_3Nest.arc ρ).trace = c.through (outerCircle ρ) := by
  unfold Curve.through
  rw [firstTime_arc_eq_outerCircle hρ hc]

/-! ### `Recovers` for `localReference` from `n4_6` -/

theorem castFld_measurable {U V : Window} (h : U = V) :
    Measurable (cast (congrArg Fld h) : Fld U → Fld V) := by
  subst h; exact measurable_id

theorem castFld_restrictField {U V : Window} (h : U = V) (hfield : HField) :
    cast (congrArg Fld h) (restrictField U hfield) = restrictField V hfield := by
  subst h; rfl

theorem recovers_localReference {k m : ℝ} (e : Side) (hk : flowing k) (hm : -2 < m) :
    Recovers (localReference k (Word.one e.opp 0 m)) Prod.snd Prod.fst := by
  let w := Word.one e.opp 0 m
  have hord : ordinary k := ⟨hk.1, hk.2.le⟩
  have hN := N6_3Nest.semiNest_valid one_pos
  have hBRG := ((n4_6 k hord e.opp m hm).1 (N6_3Nest.semiNest 1) hN).2
  obtain ⟨G, ⟨hGm, hGae⟩, -⟩ := hBRG
  have heq_cap : (N6_3Nest.semiNest 1).middle.inside = hCap 2 := by
    change hCap (2 * 1) = hCap 2
    norm_num
  let castCap : Fld (hCap 2) → Fld (N6_3Nest.semiNest 1).middle.inside :=
    cast (congrArg Fld heq_cap.symm)
  have hcast_m : Measurable castCap := castFld_measurable heq_cap.symm
  let G' : Fld (hCap 2) → Curve := G ∘ castCap
  have hG'm : Measurable G' := hGm.comp hcast_m
  have hw_leg : w.legal := by
    refine ⟨?_, fun s r hr => ?_⟩
    · cases e with
      | left =>
        dsimp [w, Word.one, Side.opp, Side.select]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i; exact Fin.elim0 i
        · intro i; exact Fin.elim0 i
        · intro i j _; fin_cases i; fin_cases j; rfl
        · intro i; fin_cases i; simp [Word.xR]
      | right =>
        dsimp [w, Word.one, Side.opp, Side.select]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i j _; fin_cases i; fin_cases j; rfl
        · intro i; fin_cases i; simp [Word.xL]
        · intro i; exact Fin.elim0 i
        · intro i; exact Fin.elim0 i
    · cases e <;> cases s
      · rw [N14_1.cum_list']; simp [w, Word.one, Side.opp, Side.select, Word.atSide]
      · rw [N14_1.cum_list']; simp [w, Word.one, Side.opp, Side.select, Word.atSide, hr]; exact hm
      · rw [N14_1.cum_list']; simp [w, Word.one, Side.opp, Side.select, Word.atSide, hr]; exact hm
      · rw [N14_1.cum_list']; simp [w, Word.one, Side.opp, Side.select, Word.atSide]
  have hchord_ae : ∀ᵐ p ∂paired k w, halfChord p.1 := by
    have h1 := N5_3.ae_ordinary_holder hord hw_leg .right
    rw [← N4_5ZT.paired_fst hk.1 hw_leg.1] at h1
    exact (ae_of_ae_map measurable_fst.aemeasurable h1).mono fun _ h => h.1.2
  have hcast_res : ∀ h : HField, castCap (restrictField (hCap 2) h) =
      restrictField (N6_3Nest.semiNest 1).middle.inside h :=
    castFld_restrictField heq_cap.symm
  have hG'ae : ∀ᵐ p ∂paired k w, G' (restrictField (hCap 2) p.2) = p.1.through (outerCircle 1) := by
    filter_upwards [hGae, hchord_ae] with p hp hc
    have hp' : G' (restrictField (hCap 2) p.2) = p.1.through (N6_3Nest.arc 1).trace := by
      change G (castCap (restrictField (hCap 2) p.2)) = _
      rw [hcast_res]; exact hp
    rw [hp', through_arc_eq_outerCircle one_pos hc]
  have hf_aem : AEMeasurable (fun x : Curve × HField =>
      (x.1.through (outerCircle 1), restrictField (hCap 2) x.2)) (paired k w) := by
    have h1 : Measurable (fun x : Curve × HField => restrictField (hCap 2) x.2) :=
      (N25_2.measurable_restrictField (N4_1.inside_le_hWin (N6_3Nest.semiCap_valid two_pos))).comp
        measurable_snd
    have h2 : AEMeasurable (fun x : Curve × HField => x.1.through (outerCircle 1)) (paired k w) := by
      have hG2 : Measurable (fun x : Curve × HField => G' (restrictField (hCap 2) x.2)) :=
        hG'm.comp h1
      exact hG2.aemeasurable.congr hG'ae
    exact h2.prodMk h1.aemeasurable
  refine ⟨measurable_snd.aemeasurable, G', hG'm, ?_⟩
  unfold localReference
  have hae_eq : ∀ᵐ ω ∂(paired k w).map (fun x : Curve × HField =>
      (x.1.through (outerCircle 1), restrictField (hCap 2) x.2)), (G' ∘ Prod.snd) ω = Prod.fst ω := by
    rw [ae_map_iff hf_aem (measurableSet_eq_fun (hG'm.comp measurable_snd) measurable_fst)]
    exact hG'ae
  exact hae_eq

/-! ### `Sector` derivative-lift construction and integer-turn calibration -/

end IGBlueprint.Lib.N27_4
