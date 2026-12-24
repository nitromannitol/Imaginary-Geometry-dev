import IGBlueprint.Lib.N71_3FinAsm
import IGBlueprint.Lib.N47_4FinTls
import IGBlueprint.Lib.N67_1FinDat

/-!
# Node 71.3: the ray of angle zero near the target

`start_in`: a start of the exchanged ray `(ray).map exchange` is, near the seed, contained in the first code of the ray. `ray_ae`: so the ray of the angle `π` in
the outward half-plane gives the clause `ray` of `Near`. No open input is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N71_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd pos)
open IGBlueprint.Lib.N43_1Fin (Trk)
open IGBlueprint.Lib.N44_1Fin.RayAux (exitW)
open IGBlueprint.Lib.N69_1Fin (ctr ctr_mem Goes Fi Om)

variable {k θ : ℝ} {b : Steps} {u : ℂ} {h : HField}

theorem root_exit (hk : flowing k) (hb : b.valid) (hu : u ∈ H) (n : ℕ) : pt u ∈ exitW u n := by
  have h1 := ((N56_9Fin.exhausts_half hk hb hu).1 n).1
  exact ⟨0, h1.1, by rw [zero_add]⟩

theorem exch_ctr (hu : u ∈ H) : exchange (pt (ctr u)) = pt u := by
  have h0 : ctr u ≠ 0 := fun e => by have := ctr_mem hu; rw [e] at this; exact lt_irrefl (0:ℝ) this
  rw [N33_1Fin.exchange_pt h0]; congr 1
  show -(-u⁻¹)⁻¹ = u
  rw [inv_neg, neg_neg, inv_inv]

/-- **A start of the exchanged ray lies in the first code of the ray.** -/
theorem start_in (hu : u ∈ H) {C : Curve} {O : Set Sph} (hO : IsOpen O) (h0 : pt u ∈ O) {β : ℝ → ℂ} {E : ℝ} (x : Trk β (ctr u) E)
    (hx : x.crv.Prefix (C.map exchange)) : ∃ R₀, ∀ r < R₀, exchange (pt (β r)) ∈ (C.through Oᶜ).trace := by
  have hi := N6_3.iso_exchange
  have h1 : Tendsto (fun r => exchange (pt (β r))) atBot (𝓝 (pt u)) := by
    rw [← exch_ctr hu]
    exact (hi.continuous.tendsto _).comp ((OnePoint.continuous_coe.tendsto _).comp x.bot)
  obtain ⟨R, hR⟩ := (h1.eventually (hO.mem_nhds h0)).exists_forall_of_atBot
  have hS : min R E ≤ E := min_le_right _ _
  have h2 := N60_4Fin.prefix_map (f := exchange) (N69_4Fin.pre_trans (x.pre hS) hx) hi.continuous.continuousOn
  rw [N1_1.map_eq_cmap hi (C.map exchange), N1_1.map_eq_cmap hi C, N1_1.cmap_invol hi N3_2.exchange_exchange] at h2
  obtain ⟨s, hs, e⟩ := h2
  have h3 : (C.part 0 s).trace = exchange '' (pt '' insert (ctr u) (β '' Iic (min R E))) := by
    rw [e, N54_1Fin.trace_map_on hi.continuous.continuousOn, Trk.trace_crv]
  have h4 : (C.part 0 s).trace ⊆ O := by
    rw [h3]
    rintro _ ⟨_, ⟨z, hz | ⟨r, hr, rfl⟩, rfl⟩, rfl⟩
    · rw [hz, exch_ctr hu]; exact h0
    · exact hR r (hr.trans (min_le_left _ _))
  rw [N15_1.trace_part C le_rfl hs.1 hs.2] at h3 h4
  have hT := N4_1.firstTime_mem C Oᶜ
  have h5 : s ≤ C.firstTime Oᶜ := by
    by_contra hc
    have hc := not_le.1 hc
    have hm : C.run (C.firstTime Oᶜ) ∈ Oᶜ := by
      have hne : {t ∈ unitInterval | C.run t ∈ Oᶜ}.Nonempty := by
        by_contra hn
        rw [not_nonempty_iff_eq_empty] at hn
        have : C.firstTime Oᶜ = 1 := by unfold Curve.firstTime; rw [hn]; simp
        linarith [hs.2]
      obtain ⟨t, ht, ht'⟩ := hne
      exact (N47_4Fin.run_firstTime_mem hO.isClosed_compl ht ht').1
    exact hm (h4 ⟨_, ⟨hT.1, hc.le⟩, rfl⟩)
  refine ⟨min R E, fun r hr => ?_⟩
  have h6 : exchange (pt (β r)) ∈ C.run '' Icc 0 s := h3 ▸ ⟨_, ⟨_, Or.inr ⟨r, hr.le, rfl⟩, rfl⟩, rfl⟩
  unfold Curve.through
  rw [N15_1.trace_part C le_rfl hT.1 hT.2]
  exact image_mono (Icc_subset_Icc_right h5) h6

/-- **The exchanged ray.** -/
theorem ray_exch (hu : u ∈ H) : ∀ᵐ g ∂(Word.bare.field 6),
    halfPath (dual 6) π (Word.bare.outerSteps 6) (ctr u) (centeredOut (dual 6) g) = (halfPath (dual 6) 0 (Word.bare.unsigned 6) u (-g)).map exchange := by
  have hk : flowing (dual 6) := N19_1Cor.dual_flow (by norm_num)
  have h1 := N43_3Fin.exchangeStep (dual 6) 0 π (Word.bare.unsigned 6) (Word.bare.outerSteps 6) u hk (N43_3Fin.steps_valid 6 .bare)
    (N47_2Fin.outerSteps_valid 6 .bare) hu (Or.inl (zero_add _).symm) (Finset.mem_insert_self _ _) N67_1Fin.outer_zero (fun x hx => by
      have := N67_1Fin.outer_changes (w := .bare) (K := 6) (y := -x⁻¹) (neg_ne_zero.2 (inv_ne_zero hx))
      rw [this, inv_neg, neg_neg, inv_inv]; rfl) fun x hx => by
      have h0 : x ≠ 0 := fun e => hx (e ▸ Finset.mem_insert_self _ _)
      have e2 : (Word.bare.outerSteps 6).value (-x⁻¹) = (Word.bare.unsigned 6).value (-(-x⁻¹)⁻¹) +
        (if -x⁻¹ < 0 then -(-π * chi (dual 6)) else -π * chi (dual 6)) := rfl
      rw [e2, inv_neg, neg_neg, inv_inv]
      unfold period
      rcases h0.lt_or_gt with h | h
      · have : ¬ -x⁻¹ < 0 := by have := inv_lt_zero.2 h; linarith
        rw [ite_eq_right this, ite_eq_left h]; ring
      · have : -x⁻¹ < 0 := by have := inv_pos.2 h; linarith
        rw [ite_eq_left this, ite_eq_right h.not_gt]; ring
  filter_upwards [N44_1Fin.ae_signed h1] with g hg
  rw [N48_1Fin.out_exch]
  exact hg

/-- **The clause `ray`.** -/
theorem ray_ae (hu : u ∈ H) : ∀ᵐ g ∂(Word.bare.field 6), ∀ (e : PlaneRay) (ϑ : ℝ → ℂ),
    Goes (dual 6) π (Word.bare.outerSteps 6) (ctr u) (centeredOut (dual 6) g) e → (∀ r, Complex.exp (ϑ r) = e.η r) →
    ∃ R₀, ∀ r < R₀, ϑ r ∈ Om u → coverIn u (Fi u (ϑ r)) ∈ (Ray.geometry hWin u (halfRay (dual 6) 0 (Word.bare.unsigned 6) u (-g)) 0).trace := by
  have hk : flowing (dual 6) := N19_1Cor.dual_flow (by norm_num)
  have hb := N43_3Fin.steps_valid 6 .bare
  filter_upwards [ray_exch hu, N44_1Fin.ae_signed (N56_9Fin.ae_geometry (θ := 0) hk hb hu)] with g h1 h2 e ϑ hg he
  obtain ⟨E, x, -, hx⟩ := hg
  rw [h1] at hx
  obtain ⟨R₀, hR⟩ := start_in hu (N56_9Fin.isOpen_exitW u 0) (root_exit hk hb hu 0) x hx
  refine ⟨R₀, fun r hr hO => ?_⟩
  have h3 := hR r hr
  have h4 : pos e (ctr u) r = ctr u + Complex.exp (ϑ r) := by rw [he, add_comm]; rfl
  rw [in_fi hu hO, h2 0]
  rwa [h4, N33_1Fin.exchange_pt (om_ne hO)] at h3

end IGBlueprint.Lib.N71_3Fin
