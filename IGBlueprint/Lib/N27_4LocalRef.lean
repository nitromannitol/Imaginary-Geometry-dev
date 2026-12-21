import IGBlueprint.S27Order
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

theorem sector_withLift_of_pairLift {V : Sector}
    (hd : DifferentiableOn ℂ V.f (halfDisk V.r))
    (hL : PairLift (closure (halfDisk V.r)) V.f V.turn) :
    ∃ α : ℂ → ℝ, V.withLift α := by
  have ho : IsOpen (halfDisk V.r) := N26_2.isOpen_halfDisk V.r
  -- On `halfDisk V.r`, `V.turn z w` extends continuously to the diagonal `w = z` as a lift of `deriv V.f z`.
  let α : ℂ → ℝ := fun z => limUnder (𝓝[≠] z) (V.turn z)
  have hderiv_ne : ∀ z ∈ halfDisk V.r, deriv V.f z ≠ 0 := by
    intro z hz
    -- Since `PairLift` gives `ArgOf (V.turn z w) ((V.f w - V.f z) / (w - z))`, the difference quotient
    -- is nonzero for all `w ≠ z` in `halfDisk V.r`, so `V.f` is injective on `halfDisk V.r`.
    have hinj : InjOn V.f (halfDisk V.r) := by
      intro u hu v hv heq
      by_contra hne
      have harg := (hL.2 u (subset_closure hu) v (subset_closure hv) hne).1
      rw [heq, sub_self, zero_div] at harg
      exact harg.1 rfl
    exact QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn ho hd hinj hz
  have htend : ∀ z ∈ halfDisk V.r, Tendsto (V.turn z) (𝓝[≠] z) (𝓝 (α z)) ∧
      ArgOf (α z) (deriv V.f z) ∧ ContinuousAt α z := by
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho z hz
    have hdiff_ball : DifferentiableOn ℂ V.f (Metric.ball z ε) := hd.mono hball
    have hdd_cont : ContinuousOn (fun p : ℂ × ℂ => N4_2.dd V.f p.1 p.2)
        (Metric.ball z ε ×ˢ Metric.ball z ε) :=
      N4_2.continuousOn_dd Metric.isOpen_ball hdiff_ball
    have hdd_z : N4_2.dd V.f z z = deriv V.f z := by simp [N4_2.dd]
    have hne_z : N4_2.dd V.f z z ≠ 0 := hdd_z.symm ▸ hderiv_ne z hz
    -- Near `(z, z)` on a small ball `B(z, δ)`, `dd V.f p.1 p.2` stays in a half-plane around `deriv V.f z`,
    -- so `V.turn p.1 p.2 - (arg_branch (dd V.f p.1 p.2))` is locally constant in `2π ℤ` on off-diagonal pairs.
    have hcont_at : ContinuousAt (fun p : ℂ × ℂ => N4_2.dd V.f p.1 p.2 / deriv V.f z) (z, z) := by
      have hmem_zz : (z, z) ∈ Metric.ball z ε ×ˢ Metric.ball z ε :=
        ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε⟩
      have h1 := hdd_cont.continuousAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hmem_zz)
      exact h1.div_const (deriv V.f z)
    have hval1 : N4_2.dd V.f z z / deriv V.f z = 1 := by
      rw [hdd_z]; exact div_self (hderiv_ne z hz)
    have hre_pos : ∀ᶠ p in 𝓝 (z, z), 0 < (N4_2.dd V.f p.1 p.2 / deriv V.f z).re := by
      have h0 : 0 < (N4_2.dd V.f z z / deriv V.f z).re := by rw [hval1]; simp
      exact (Complex.continuous_re.continuousAt.comp hcont_at).tendsto.eventually (Ioi_mem_nhds h0)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hre_pos
    obtain ⟨s₁, hs₁, s₂, hs₂, hsp⟩ := hre_pos
    obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.mem_nhds_iff.1 hs₁
    obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.mem_nhds_iff.1 hs₂
    let δ := min ε (min δ₁ δ₂)
    have hδ : 0 < δ := lt_min hε (lt_min hδ₁ hδ₂)
    have hBsub : Metric.ball z δ ⊆ halfDisk V.r :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball
    have hBpos : ∀ u ∈ Metric.ball z δ, ∀ v ∈ Metric.ball z δ,
        0 < (N4_2.dd V.f u v / deriv V.f z).re := fun u hu v hv =>
      hsp (hB₁ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hu))
        (hB₂ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hv))
    let β := Complex.arg (deriv V.f z)
    let g : ℂ × ℂ → ℝ := fun p => β + Complex.arg (N4_2.dd V.f p.1 p.2 / deriv V.f z)
    have hg_cont : ContinuousOn g (Metric.ball z δ ×ˢ Metric.ball z δ) := by
      refine continuousOn_const.add ?_
      refine Complex.continuousOn_arg.comp ?_ fun p hp => Or.inl (hBpos p.1 hp.1 p.2 hp.2)
      exact (hdd_cont.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _))
        (Metric.ball_subset_ball (min_le_left _ _)))).div_const _
    have hg_arg : ∀ p ∈ Metric.ball z δ ×ˢ Metric.ball z δ, ArgOf (g p) (N4_2.dd V.f p.1 p.2) := by
      intro p hp
      have hpos := hBpos p.1 hp.1 p.2 hp.2
      have hqne : N4_2.dd V.f p.1 p.2 / deriv V.f z ≠ 0 := fun h0 => by
        rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
      have hdne : N4_2.dd V.f p.1 p.2 ≠ 0 := left_ne_zero_of_mul (by
        rwa [div_eq_mul_inv] at hqne)
      refine ⟨hdne, ?_⟩
      have h1 : cis β * ‖deriv V.f z‖ = deriv V.f z := by
        simpa [cis, β, mul_comm] using Complex.norm_mul_exp_arg_mul_I (deriv V.f z)
      have h2 : cis (Complex.arg (N4_2.dd V.f p.1 p.2 / deriv V.f z)) *
          ‖N4_2.dd V.f p.1 p.2 / deriv V.f z‖ = N4_2.dd V.f p.1 p.2 / deriv V.f z := by
        simpa [cis, mul_comm] using Complex.norm_mul_exp_arg_mul_I (N4_2.dd V.f p.1 p.2 / deriv V.f z)
      have hcis : cis (g p) = cis β * cis (Complex.arg (N4_2.dd V.f p.1 p.2 / deriv V.f z)) := by
        simp [g, cis, Complex.exp_add, add_mul]
      rw [hcis]
      have hne_dn : (‖deriv V.f z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hderiv_ne z hz)
      have hnorm_eq : (‖N4_2.dd V.f p.1 p.2‖ : ℂ) = ‖deriv V.f z‖ * ‖N4_2.dd V.f p.1 p.2 / deriv V.f z‖ := by
        rw [norm_div, Complex.ofReal_div, mul_div_cancel₀ _ hne_dn]
      calc N4_2.dd V.f p.1 p.2
          = (N4_2.dd V.f p.1 p.2 / deriv V.f z) * deriv V.f z :=
            (div_mul_cancel₀ _ (hderiv_ne z hz)).symm
        _ = (cis (Complex.arg (N4_2.dd V.f p.1 p.2 / deriv V.f z)) *
              ‖N4_2.dd V.f p.1 p.2 / deriv V.f z‖) * (cis β * ‖deriv V.f z‖) := by rw [h2, h1]
        _ = (‖deriv V.f z‖ * ‖N4_2.dd V.f p.1 p.2 / deriv V.f z‖) *
              (cis β * cis (Complex.arg (N4_2.dd V.f p.1 p.2 / deriv V.f z))) := by ring
        _ = ‖N4_2.dd V.f p.1 p.2‖ *
              (cis β * cis (Complex.arg (N4_2.dd V.f p.1 p.2 / deriv V.f z))) := by rw [hnorm_eq]
    -- Helper: any two points in `B(z, δ) \ {u}` are connected by a 1- or 2-segment path in `B(z, δ) \ {u}`.
    have hball_diff_const : ∀ u ∈ Metric.ball z δ, ∀ (F : ℂ → ℝ),
        ContinuousOn F (Metric.ball z δ \ {u}) →
        MapsTo F (Metric.ball z δ \ {u}) N4_5.TT →
        ∀ v₁ ∈ Metric.ball z δ \ {u}, ∀ v₂ ∈ Metric.ball z δ \ {u}, F v₁ = F v₂ := by
      intro u hu F hFc hFT v₁ hv₁ v₂ hv₂
      have hseg_const : ∀ a b : ℂ, a ∈ Metric.ball z δ → b ∈ Metric.ball z δ →
          u ∉ segment ℝ a b → F a = F b := by
        intro a b ha hb hnu
        have hsub : segment ℝ a b ⊆ Metric.ball z δ \ {u} := fun w hw =>
          ⟨convex_ball z δ |>.segment_subset ha hb hw, fun hwu => hnu (hwu ▸ hw)⟩
        exact (convex_segment a b).isPreconnected.constant_of_mapsTo N4_5.isDiscrete_TT
          (hFc.mono hsub) (hFT.mono_left hsub) (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
      by_cases h12 : u ∉ segment ℝ v₁ v₂
      · exact hseg_const v₁ v₂ hv₁.1 hv₂.1 h12
      · -- `u` lies on the segment `[v₁, v₂]`; perturb `u` perpendicularly by `r * I * (v₂ - v₁)`.
        have hv12 : v₂ - v₁ ≠ 0 := by
          intro h0
          have heq : v₂ = v₁ := sub_eq_zero.1 h0
          rw [heq, segment_same, mem_singleton_iff] at h12
          exact hv₁.2 (not_not.1 h12).symm
        have hdu : 0 < δ - dist u z := sub_pos.2 (Metric.mem_ball.1 hu)
        let r : ℝ := (δ - dist u z) / (2 * ‖v₂ - v₁‖)
        have hr : 0 < r := div_pos hdu (mul_pos two_pos (norm_pos_iff.2 hv12))
        let m : ℂ := u + (r : ℂ) * Complex.I * (v₂ - v₁)
        have hm_ball : m ∈ Metric.ball z δ := by
          rw [Metric.mem_ball]
          calc dist m z ≤ dist m u + dist u z := dist_triangle _ _ _
            _ = ‖(r : ℂ) * Complex.I * (v₂ - v₁)‖ + dist u z := by
                rw [dist_eq_norm, show m - u = (r : ℂ) * Complex.I * (v₂ - v₁) by ring]
            _ = r * ‖v₂ - v₁‖ + dist u z := by
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
                  Complex.norm_I, mul_one]
            _ = (δ - dist u z) / 2 + dist u z := by
                dsimp [r]; field_simp [(norm_pos_iff.2 hv12).ne']
            _ < δ := by linarith
        have hnot_seg : ∀ v : ℂ, v ∈ Metric.ball z δ \ {u} →
            (∃ t : ℝ, v - u = (t : ℂ) * (v₂ - v₁)) → u ∉ segment ℝ v m := by
          intro v hv ⟨t, ht⟩ ⟨a, b, ha, hb, hab, heq⟩
          have h1 : (a : ℂ) * (v - u) + (b : ℂ) * (m - u) = 0 := by
            have h0 : (a : ℂ) * v + (b : ℂ) * m = u := by
              simpa [Complex.real_smul] using heq
            calc (a : ℂ) * (v - u) + (b : ℂ) * (m - u)
                = ((a : ℂ) * v + (b : ℂ) * m) - ((a + b : ℝ) : ℂ) * u := by push_cast; ring
              _ = u - 1 * u := by rw [h0, hab, Complex.ofReal_one]
              _ = 0 := by ring
          have hm_sub : m - u = (r : ℂ) * Complex.I * (v₂ - v₁) := by dsimp [m]; ring
          rw [ht, hm_sub] at h1
          have h2 : (((a * t : ℝ) : ℂ) + ((b * r : ℝ) : ℂ) * Complex.I) * (v₂ - v₁) = 0 := by
            push_cast; linear_combination h1
          have h3 : ((a * t : ℝ) : ℂ) + ((b * r : ℝ) : ℂ) * Complex.I = 0 :=
            (mul_eq_zero.1 h2).resolve_right hv12
          have him := congrArg Complex.im h3
          simp at him
          have hb0 : b = 0 := him.resolve_right hr.ne'
          have ha1 : a = 1 := by linarith
          rw [ha1, hb0] at heq
          simp at heq
          exact hv.2 (by simpa using heq)
        obtain ⟨a₀, b₀, ha₀, hb₀, hab₀, heq₀⟩ := not_not.1 h12
        have hu_line : u = (a₀ : ℂ) * v₁ + (b₀ : ℂ) * v₂ := by
          simpa [Complex.real_smul] using heq₀.symm
        have hv1_col : ∃ t : ℝ, v₁ - u = (t : ℂ) * (v₂ - v₁) :=
          ⟨-b₀, by
            have ha' : (a₀ : ℂ) = 1 - (b₀ : ℂ) := by exact_mod_cast (by linarith : a₀ = 1 - b₀)
            rw [hu_line, ha']; push_cast; ring⟩
        have hv2_col : ∃ t : ℝ, v₂ - u = (t : ℂ) * (v₂ - v₁) :=
          ⟨a₀, by
            have hb' : (b₀ : ℂ) = 1 - (a₀ : ℂ) := by exact_mod_cast (by linarith : b₀ = 1 - a₀)
            rw [hu_line, hb']; push_cast; ring⟩
        have h1m := hseg_const v₁ m hv₁.1 hm_ball (hnot_seg v₁ hv₁ hv1_col)
        have hm2 := hseg_const m v₂ hm_ball hv₂.1 (by
          rw [segment_symm]; exact hnot_seg v₂ hv₂ hv2_col)
        exact h1m.trans hm2
    let fdiff : ℂ → ℂ → ℝ := fun u v => V.turn u v - g (u, v)
    have hfdiff_symm : ∀ u v, u ∈ Metric.ball z δ → v ∈ Metric.ball z δ → u ≠ v →
        fdiff u v = fdiff v u := by
      intro u v hu hv huv
      have ht := (hL.2 u (subset_closure (hBsub hu)) v (subset_closure (hBsub hv)) huv).2
      have hd_symm : N4_2.dd V.f u v = N4_2.dd V.f v u := by
        simp only [N4_2.dd, if_neg huv, if_neg huv.symm]
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      simp only [fdiff, g, ht, hd_symm]
    have hfdiff_TT : ∀ u ∈ Metric.ball z δ, ∀ v ∈ Metric.ball z δ \ {u}, fdiff u v ∈ N4_5.TT := by
      intro u hu v hv
      have hne : u ≠ v := Ne.symm hv.2
      have h1 := (hL.2 u (subset_closure (hBsub hu)) v (subset_closure (hBsub hv.1)) hne).1
      have h2 := hg_arg (u, v) ⟨hu, hv.1⟩
      have hdd : N4_2.dd V.f u v = (V.f v - V.f u) / (v - u) := by
        rw [N4_2.dd, if_neg hne]
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      rw [hdd] at h2
      have hsub1 := N4_5X.argOf_sub_mem_TT h1
      have hsub2 := N4_5X.argOf_sub_mem_TT h2
      obtain ⟨n₁, hn₁⟩ := hsub1
      obtain ⟨n₂, hn₂⟩ := hsub2
      refine ⟨n₁ - n₂, ?_⟩
      change ((n₁ - n₂ : ℤ) • (2 * Real.pi)) = V.turn u v - g (u, v)
      have e1 : (n₁ : ℝ) * (2 * Real.pi) = V.turn u v - Complex.arg ((V.f v - V.f u) / (v - u)) := by
        simpa [zsmul_eq_mul] using hn₁
      have e2 : (n₂ : ℝ) * (2 * Real.pi) = g (u, v) - Complex.arg ((V.f v - V.f u) / (v - u)) := by
        simpa [zsmul_eq_mul] using hn₂
      rw [zsmul_eq_mul]; push_cast
      linarith
    have hfdiff_cont : ∀ u ∈ Metric.ball z δ, ContinuousOn (fdiff u) (Metric.ball z δ \ {u}) := by
      intro u hu
      have hc1 : ContinuousOn (fun v => V.turn u v) (Metric.ball z δ \ {u}) :=
        hL.1.comp (continuousOn_const.prodMk continuousOn_id) fun v hv =>
          ⟨subset_closure (hBsub hu), subset_closure (hBsub hv.1), Ne.symm hv.2⟩
      have hc2 : ContinuousOn (fun v => g (u, v)) (Metric.ball z δ \ {u}) :=
        hg_cont.comp (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨hu, hv.1⟩
      exact hc1.sub hc2
    let w₀ : ℂ := z + ((δ / 2 : ℝ) : ℂ)
    have hw₀_mem : w₀ ∈ Metric.ball z δ \ {z} := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, show w₀ - z = ((δ / 2 : ℝ) : ℂ) by dsimp [w₀]; ring,
          Complex.norm_real, Real.norm_of_nonneg (half_pos hδ).le]
        linarith
      · intro h0
        have h1 : ((δ / 2 : ℝ) : ℂ) = 0 := by
          have : w₀ - z = 0 := by rw [← h0]; exact sub_self _
          simpa [w₀] using this
        have : δ / 2 = 0 := by exact_mod_cast h1
        linarith
    let C : ℝ := fdiff z w₀
    have hC_TT : C ∈ N4_5.TT := hfdiff_TT z (Metric.mem_ball_self hδ) w₀ hw₀_mem
    have hfdiff_eq : ∀ u ∈ Metric.ball z δ, ∀ v ∈ Metric.ball z δ, u ≠ v → fdiff u v = C := by
      intro u hu v hv huv
      by_cases huz : u = z
      · rw [huz]
        exact hball_diff_const z (Metric.mem_ball_self hδ) (fdiff z)
          (hfdiff_cont z (Metric.mem_ball_self hδ)) (hfdiff_TT z (Metric.mem_ball_self hδ))
          v ⟨hv, Ne.symm (by rwa [← huz])⟩ w₀ hw₀_mem
      · by_cases hvz : v = z
        · rw [hvz, hfdiff_symm u z hu (Metric.mem_ball_self hδ) huz]
          exact hball_diff_const z (Metric.mem_ball_self hδ) (fdiff z)
            (hfdiff_cont z (Metric.mem_ball_self hδ)) (hfdiff_TT z (Metric.mem_ball_self hδ))
            u ⟨hu, huz⟩ w₀ hw₀_mem
        · have h1 := hball_diff_const u hu (fdiff u) (hfdiff_cont u hu) (hfdiff_TT u hu)
            v ⟨hv, huv.symm⟩ z ⟨Metric.mem_ball_self hδ, Ne.symm huz⟩
          have h2 := hfdiff_symm u z hu (Metric.mem_ball_self hδ) huz
          have h3 := hball_diff_const z (Metric.mem_ball_self hδ) (fdiff z)
            (hfdiff_cont z (Metric.mem_ball_self hδ)) (hfdiff_TT z (Metric.mem_ball_self hδ))
            u ⟨hu, huz⟩ w₀ hw₀_mem
          exact h1.trans (h2.trans h3)
    have hturn_lim : ∀ u ∈ Metric.ball z δ, Tendsto (V.turn u) (𝓝[≠] u) (𝓝 (g (u, u) + C)) := by
      intro u hu
      have hg_lim : Tendsto (fun v => g (u, v) + C) (𝓝[≠] u) (𝓝 (g (u, u) + C)) := by
        have hcu : ContinuousAt (fun v => g (u, v)) u :=
          (hg_cont.continuousAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hu, hu⟩)).comp
            (continuousAt_const.prodMk continuousAt_id)
        exact (hcu.tendsto.add_const C).mono_left nhdsWithin_le_nhds
      refine hg_lim.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hu),
        self_mem_nhdsWithin] with v hv hvu
      have hfe := hfdiff_eq u hu v hv (Ne.symm hvu)
      change V.turn u v - g (u, v) = C at hfe
      linarith
    have hα_eq : ∀ u ∈ Metric.ball z δ, α u = g (u, u) + C := by
      intro u hu
      haveI : (𝓝[≠] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
        rw [closure_compl_singleton]; trivial)
      exact (hturn_lim u hu).limUnder_eq
    have hαz := hα_eq z (Metric.mem_ball_self hδ)
    refine ⟨hαz.symm ▸ hturn_lim z (Metric.mem_ball_self hδ), ?_, ?_⟩
    · have harg_z := hg_arg (z, z) ⟨Metric.mem_ball_self hδ, Metric.mem_ball_self hδ⟩
      rw [hdd_z] at harg_z
      obtain ⟨n, hn⟩ := hC_TT
      have hCn : C = (n : ℝ) * (2 * Real.pi) := by simpa [zsmul_eq_mul] using hn.symm
      rw [hαz, hCn]
      refine ⟨harg_z.1, ?_⟩
      rw [cis, Complex.ofReal_add, add_mul, Complex.exp_add]
      have hexp1 : Complex.exp (((n : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) = 1 := by
        simpa [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I n
      rw [hexp1, mul_one]
      exact harg_z.2
    · have hdiag : ContinuousAt (fun u => g (u, u) + C) z :=
        ((hg_cont.continuousAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
          ⟨Metric.mem_ball_self hδ, Metric.mem_ball_self hδ⟩)).comp
          (continuousAt_id.prodMk continuousAt_id)).add continuousAt_const
      refine hdiag.congr ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with u hu
      exact (hα_eq u hu).symm
  refine ⟨α, ⟨?_, ?_⟩, fun z hz => (htend z hz).1⟩
  · exact fun z hz => (htend z hz).2.2.continuousWithinAt
  · exact fun z hz => (htend z hz).2.1

end IGBlueprint.Lib.N27_4
