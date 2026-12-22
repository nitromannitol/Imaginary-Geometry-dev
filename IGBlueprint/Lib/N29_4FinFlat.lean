import IGBlueprint.Lib.N29_4FinJ
import IGBlueprint.Lib.N29_4FinPart

/-! # Node 29.4: the first coefficient is constant when the capacity is -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Ito
open QuantumZipper (greenH)
local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → HalfPath} {w : Word} {G : Set Ω} {Wb : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {M : ℝ} {ω : Ω}
  {q b : ℝ}

/-- The capacity along the path as a real process. -/
def Cp (X : Ω → HalfPath) (ω : Ω) (s : ℝ≥0) : ℝ := (X ω).cap s

/-- **The isometry** along a nondecreasing family of stopping times. -/
theorem iso [IsProbabilityMeasure P] (hc : Core P F X q w b G Wb e) (hw : w.legal) (hq : 0 < q)
    (hM : A0 w ≤ M) {ρ : ℝ≥0 → Ω → ℝ≥0} (hρ : ∀ u, ST (nullAugmented F P) (ρ u))
    (hmono : ∀ ω, Monotone fun u => ρ u ω) {s t : ℝ≥0} (hst : s ≤ t) :
    cc q ^ 2 * ∫ ω, (St G (Sg X w G Wb e M) (Al X w Wb e) (ρ t ω) ω -
      St G (Sg X w G Wb e M) (Al X w Wb e) (ρ s ω) ω) ^ 2 ∂P =
    ∫ ω, (St G (Sg X w G Wb e M) (Cp X) (ρ t ω) ω - St G (Sg X w G Wb e M) (Cp X) (ρ s ω) ω) ∂P := by
  set S := Sg X w G Wb e M with hS
  have hSst := hc.Sst hw M
  have h1 := (fairA hc hw hq hM).martT hc.ae hSst hρ hmono
  have h2 := (fairAA hc hw hq hM).martT hc.ae hSst hρ hmono
  have e1 : (fun u ω => St G S (fun ω s => cc q ^ 2 * Al X w Wb e ω s ^ 2 - ((X ω).cap s : ℝ)) (ρ u ω) ω) =
      fun u ω => cc q ^ 2 * St G S (Al X w Wb e) (ρ u ω) ω ^ 2 - St G S (Cp X) (ρ u ω) ω := by
    funext u ω; unfold St Cp; split_ifs <;> simp
  rw [e1] at h2
  obtain ⟨C, hC0, hC⟩ := (hc.regA hw hM).St_bdd
  obtain ⟨D, hD0, hD⟩ := (hc.regC hw hM).St_bdd
  have hAm := fun u => (h1.1 u).measurable
  have hκm : ∀ u, Measurable[N1_1.tcFilt hρ hmono u] fun ω => St G S (Cp X) (ρ u ω) ω := fun u => by
    have h3 := ((hAm u).pow_const 2).const_mul (cc q ^ 2)
    have h4 := h3.sub (h2.1 u).measurable
    convert h4 using 1
    funext ω
    change _ = cc q ^ 2 * St G S (Al X w Wb e) (ρ u ω) ω ^ 2 -
      (cc q ^ 2 * St G S (Al X w Wb e) (ρ u ω) ω ^ 2 - St G S (Cp X) (ρ u ω) ω)
    ring
  have h5 := integral_mul_sq (K := max C D) h1 h2 hAm hκm (fun t ω => (hC ω _).trans (le_max_left _ _))
    (fun t ω => (hD ω _).trans (le_max_right _ _)) hst (Y := fun _ => 1) measurable_const (C := 1)
    (fun _ => by simp)
  simpa using h5

theorem St_cap_mono (hc : Pre P F X w G Wb e) (S : Ω → ℝ≥0) (ω : Ω) : Monotone (St G S (Cp X) · ω) := by
  intro s t hst
  unfold St Cp
  by_cases hω : ω ∈ G
  · simp only [hω, if_true]
    exact_mod_cast cap_mono (hc.val ω hω) (min_le_min_right _ hst)
  · simp [hω]

theorem flat_step [IsProbabilityMeasure P] (hc : Core P F X q w b G Wb e) (hw : w.legal) (hq : 0 < q)
    (hM : A0 w ≤ M) {r t : ℝ≥0} (hrt : r ≤ t) :
    ∀ᵐ ω ∂P, St G (Sg X w G Wb e M) (Cp X) r ω = St G (Sg X w G Wb e M) (Cp X) t ω →
      St G (Sg X w G Wb e M) (Al X w Wb e) t ω = St G (Sg X w G Wb e M) (Al X w Wb e) r ω := by
  set S := Sg X w G Wb e M with hS
  set A := St G S (Al X w Wb e) with hAd
  set κ := St G S (Cp X) with hκd
  have hAr := hc.regA hw hM
  have hκr : Reg P F G S (Cp X) := hc.regC hw hM
  have hκmono : ∀ ω, Monotone (κ · ω) := St_cap_mono hc.toPre S
  have hcc := cc_pos hq
  set E : Set Ω := {ω | κ r ω = κ t ω} with hE
  have hEm : MeasurableSet E := measurableSet_eq_fun
    ((hκr.meas r).mono ((nullAugmented F P).le _) le_rfl)
    ((hκr.meas t).mono ((nullAugmented F P).le _) le_rfl)
  have hAm : ∀ u, Measurable (A u) := fun u => (hAr.meas u).mono ((nullAugmented F P).le _) le_rfl
  obtain ⟨C, hC0, hC⟩ := hAr.St_bdd
  have key : ∀ ε > 0, ∫ ω in E, (A t ω - A r ω) ^ 2 ∂P ≤ ε / cc q ^ 2 := by
    intro ε hε
    set V : ℝ≥0 → Ω → ℝ := fun u ω => κ u ω - κ (min u r) ω with hV
    have hVm : ∀ u, Measurable[nullAugmented F P u] (V u) := fun u =>
      (hκr.meas u).sub ((hκr.meas (min u r)).mono ((nullAugmented F P).mono (min_le_left _ _)) le_rfl)
    have hVc : ∀ ω, Continuous (V · ω) := fun ω =>
      (hκr.St_cont ω).sub ((hκr.St_cont ω).comp (continuous_id.min continuous_const))
    set τ : Ω → ℝ≥0 := fun ω => hittingBtwn V (Ici ε) 0 t ω with hτ
    have hτst : ST (nullAugmented F P) τ :=
      QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed (𝓕 := nullAugmented F P)
        (fun u => hVm u) hVc isClosed_Ici t
    have hτt : ∀ ω, τ ω ≤ t := fun ω => hittingBtwn_le ω
    have hrτ : ∀ ω, r ≤ τ ω := fun ω => by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨j, hj, hj2⟩ := (hittingBtwn_lt_iff r hrt).1 hlt
      have : V j ω = 0 := by simp only [hV]; rw [min_eq_left hj.2.le, sub_self]
      rw [mem_Ici, this] at hj2; linarith
    have hτE : ∀ ω ∈ E, τ ω = t := fun ω hω => by
      by_contra hne
      obtain ⟨j, hj, hj2⟩ := (hittingBtwn_lt_iff t le_rfl).1 (lt_of_le_of_ne (hτt ω) hne)
      have h1 : κ j ω ≤ κ t ω := hκmono ω hj.2.le
      rcases le_total j r with hjr | hjr
      · have : V j ω = 0 := by simp only [hV]; rw [min_eq_left hjr, sub_self]
        rw [mem_Ici, this] at hj2; linarith
      · have : V j ω ≤ 0 := by
          simp only [hV]; rw [min_eq_right hjr]
          have : κ r ω = κ t ω := hω
          linarith
        rw [mem_Ici] at hj2; linarith
    have hρst : ∀ u, ST (nullAugmented F P) fun ω => min u (τ ω) := fun u => by
      have := (isStoppingTime_const (nullAugmented F P) u).min hτst
      convert this using 2 with ω
      exact WithTop.coe_min _ _
    have h1 := iso hc hw hq hM (ρ := fun u ω => min u (τ ω)) hρst
      (fun ω u v h => min_le_min_right _ h) hrt
    simp only [min_eq_right (hτt _), min_eq_left (hrτ _)] at h1
    have h2 : ∫ ω, (κ (τ ω) ω - κ r ω) ∂P ≤ ε := by
      have hi : Integrable (fun ω => κ (τ ω) ω - κ r ω) P := by
        obtain ⟨D, hD0, hD⟩ := hκr.St_bdd
        exact bint ((hκr.at hτst).sub ((hκr.meas r).mono ((nullAugmented F P).le _) le_rfl))
          (C := D + D) fun ω => (abs_sub _ _).trans (add_le_add (hD ω _) (hD ω _))
      calc _ ≤ ∫ _, ε ∂P := integral_mono hi (integrable_const _) fun ω => by
            have h3 := Zhan.mem_closure_compl_of_le_hittingBtwn (N := t) (F := Ici ε) (hVc ω)
              (by simp [hV]; exact hε) (le_refl (τ ω))
            rw [compl_Ici, closure_Iio] at h3
            have h4 : V (τ ω) ω ≤ ε := h3
            simp only [hV] at h4
            rwa [min_eq_right (hrτ ω)] at h4
        _ = ε := by simp
    have h3 : ∫ ω in E, (A t ω - A r ω) ^ 2 ∂P ≤ ∫ ω, (A (τ ω) ω - A r ω) ^ 2 ∂P := by
      have h4 : ∫ ω in E, (A t ω - A r ω) ^ 2 ∂P = ∫ ω in E, (A (τ ω) ω - A r ω) ^ 2 ∂P :=
        setIntegral_congr_fun hEm fun ω hω => by simp only [hτE ω hω]
      rw [h4]
      refine setIntegral_le_integral ?_ (ae_of_all _ fun ω => sq_nonneg _)
      exact bint (((hAr.at hτst).sub (hAm r)).pow_const 2) (C := (C + C) ^ 2) fun ω => by
        rw [abs_pow]
        gcongr
        exact (abs_sub _ _).trans (add_le_add (hC ω _) (hC ω _))
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ (∫ ω, (A (τ ω) ω - A r ω) ^ 2 ∂P) * cc q ^ 2 := by gcongr
      _ = ∫ ω, (κ (τ ω) ω - κ r ω) ∂P := by rw [mul_comm]; exact h1
      _ ≤ ε := h2
  have h0 : ∫ ω in E, (A t ω - A r ω) ^ 2 ∂P = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) (integral_nonneg fun ω => sq_nonneg _)
    have := key (δ * cc q ^ 2) (by positivity)
    rwa [mul_div_cancel_right₀ _ (by positivity), ← zero_add δ] at this
  have hint : Integrable (fun ω => (A t ω - A r ω) ^ 2) (P.restrict E) :=
    (bint (((hAm t).sub (hAm r)).pow_const 2) (C := (C + C) ^ 2) fun ω => by
        rw [abs_pow]
        gcongr
        exact (abs_sub _ _).trans (add_le_add (hC ω _) (hC ω _))).restrict
  have h1 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint).1 h0
  rw [Filter.EventuallyEq, ae_restrict_iff' hEm] at h1
  filter_upwards [h1] with ω hω hωE
  have := hω hωE
  simp only [Pi.zero_apply] at this
  linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]

/-- **The first coefficient is a function of the capacity.** -/
theorem flatA [IsProbabilityMeasure P] (hc : Core P F X q w b G Wb e) (hw : w.legal) (hq : 0 < q) :
    ∀ᵐ ω ∂P, ∀ s t, (X ω).cap s = (X ω).cap t → Al X w Wb e ω s = Al X w Wb e ω t := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have h1 : ∀ᵐ ω ∂P, ∀ n : ℕ, A0 w ≤ n → ∀ r ∈ D, ∀ t ∈ D, r ≤ t →
      St G (Sg X w G Wb e n) (Cp X) r ω = St G (Sg X w G Wb e n) (Cp X) t ω →
      St G (Sg X w G Wb e n) (Al X w Wb e) t ω = St G (Sg X w G Wb e n) (Al X w Wb e) r ω := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : A0 w ≤ n
    · refine Eventually.mono ((ae_ball_iff hDc).2 fun r _ => (ae_ball_iff hDc).2 fun t _ => ?_)
        fun ω h _ => h
      by_cases hrt : r ≤ t
      · filter_upwards [flat_step hc hw hq hn hrt] with ω h _ using h
      · exact ae_of_all _ fun ω h => absurd h hrt
    · exact ae_of_all _ fun ω h => absurd h hn
  filter_upwards [h1, hc.ae] with ω h hω
  have hcapc := cap_cont (hc.val ω hω)
  have hAc := hc.Ac hw hω
  have hcapm := cap_mono (hc.val ω hω)
  -- the statement on the countable set
  have h2 : ∀ r ∈ D, ∀ t ∈ D, r ≤ t → (X ω).cap r = (X ω).cap t →
      Al X w Wb e ω t = Al X w Wb e ω r := by
    intro r hr t ht hrt hcap
    obtain ⟨M₀, hM₀⟩ := hc.exhaust hw ω t
    obtain ⟨n, hn⟩ := exists_nat_ge (max M₀ (A0 w))
    have h3 := hM₀ n ((le_max_left _ _).trans hn)
    have h4 := h n ((le_max_right _ _).trans hn) r hr t ht hrt
    rw [St_eq hω h3, St_eq hω (hrt.trans h3), St_eq hω h3, St_eq hω (hrt.trans h3)] at h4
    exact h4 (by simp only [Cp, hcap])
  have h3 : ∀ s t, s < t → (X ω).cap s = (X ω).cap t → Al X w Wb e ω s = Al X w Wb e ω t := by
    intro s t hst hcap
    have hconst : ∀ r ∈ Icc s t, (X ω).cap r = (X ω).cap s := fun r hr =>
      le_antisymm (hcap ▸ hcapm hr.2) (hcapm hr.1)
    obtain ⟨m, hm⟩ := exists_between hst
    have hcl : ∀ x ∈ Icc s t, x ∈ closure (Ioo s t ∩ D) := fun x hx => by
      have h6 : closure (Ioo s t) ⊆ closure (Ioo s t ∩ D) :=
        closure_minimal (hDd.open_subset_closure_inter isOpen_Ioo) isClosed_closure
      rw [closure_Ioo hst.ne] at h6
      exact h6 hx
    obtain ⟨d, hd, hdD⟩ := hDd.exists_between hst
    have hsub : closure (Ioo s t ∩ D) ⊆ {x | Al X w Wb e ω x = Al X w Wb e ω d} := by
      refine closure_minimal (fun x hx => ?_) (isClosed_eq hAc continuous_const)
      have e1 : (X ω).cap x = (X ω).cap d := by
        rw [hconst x (Ioo_subset_Icc_self hx.1), hconst d (Ioo_subset_Icc_self hdD)]
      rcases le_total x d with h5 | h5
      · exact (h2 x hx.2 d hd h5 e1).symm
      · exact h2 d hd x hx.2 h5 e1.symm
    have h5 : Al X w Wb e ω s = Al X w Wb e ω d := hsub (hcl s (left_mem_Icc.2 hst.le))
    have h6 : Al X w Wb e ω t = Al X w Wb e ω d := hsub (hcl t (right_mem_Icc.2 hst.le))
    rw [h5, h6]
  intro s t hcap
  rcases lt_trichotomy s t with h4 | h4 | h4
  · exact h3 s t h4 hcap
  · rw [h4]
  · exact (h3 t s h4 hcap.symm).symm

/-! ### Shrinking the good set -/

theorem Sg_congr {G' : Set Ω} (h1 : ω ∈ G) (h2 : ω ∈ G') : Sg X w G' Wb e M ω = Sg X w G Wb e M ω := by
  unfold Sg hittingBtwn Zs
  simp only [h1, h2, if_true]

theorem Pre.shrink (h : Pre P F X w G Wb e) {G' : Set Ω} (hsub : G' ⊆ G) (hm : MeasurableSet G')
    (h0 : P G'ᶜ = 0) : Pre P F X w G' Wb e := by
  have hGt : ∀ t, MeasurableSet[nullAugmented F P t] G' := fun t => by
    have := (measurableSet_nullAugmented_of_null (𝓕 := F) hm.compl h0 t).compl
    rwa [compl_compl] at this
  have hcut : ∀ {f : Ω → ℝ} {t : ℝ≥0}, Measurable[nullAugmented F P t] (fun ω => if ω ∈ G then f ω else 0) →
      Measurable[nullAugmented F P t] fun ω => if ω ∈ G' then f ω else 0 := fun {f t} hf => by
    have e1 : (fun ω => if ω ∈ G' then f ω else 0) =
        fun ω => if ω ∈ G' then (if ω ∈ G then f ω else 0) else 0 := by
      funext ω
      by_cases hω : ω ∈ G'
      · simp [hω, hsub hω]
      · simp [hω]
    rw [e1]
    exact Measurable.ite (m := nullAugmented F P t) (hGt t) hf measurable_const
  exact ⟨hm, h0, fun ω hω => h.val ω (hsub hω), h.ηm, fun ω hω => h.Wc ω (hsub hω),
    fun ω hω => h.Wi ω (hsub hω), fun t => hcut (h.Wa t), fun t => hcut (h.Aa t)⟩

theorem Core.shrink (h : Core P F X q w b G Wb e) (hw : w.legal) {G' : Set Ω} (hsub : G' ⊆ G)
    (hm : MeasurableSet G') (h0 : P G'ᶜ = 0) : Core P F X q w b G' Wb e := by
  have hae : ∀ᵐ ω ∂P, ω ∈ G' := by rw [ae_iff]; exact h0
  have hred : ∀ M, ∀ θ : Ω → ℝ≥0, ST (nullAugmented F P) θ → (∀ ω, θ ω ≤ Sg X w G' Wb e M ω) →
      ∃ θ' : Ω → ℝ≥0, ST (nullAugmented F P) θ' ∧ (∀ ω, θ' ω ≤ Sg X w G Wb e M ω) ∧
        ∀ᵐ ω ∂P, θ ω = θ' ω := by
    intro M θ hθ hle
    refine ⟨fun ω => min (θ ω) (Sg X w G Wb e M ω), ?_, fun ω => min_le_right _ _, ?_⟩
    · have := hθ.min (h.Sst hw M)
      convert this using 2 with ω
      exact WithTop.coe_min _ _
    · filter_upwards [hae] with ω hω
      rw [min_eq_left]
      rw [← Sg_congr (hsub hω) hω]; exact hle ω
  refine { h.toPre.shrink hsub hm h0 with fair1 := fun z => ?_, fair2 := fun z v hd => ?_ }
  · obtain ⟨c₀, hc₀⟩ := h.fair1 z
    refine ⟨c₀, fun M hM hz θ hθ hle => ?_⟩
    obtain ⟨θ', h1, h2, h3⟩ := hred M θ hθ hle
    rw [← hc₀ M hM hz θ' h1 h2]
    exact integral_congr_ae (h3.mono fun ω hω => by simp only [hω])
  · obtain ⟨c₀, hc₀⟩ := h.fair2 z v hd
    refine ⟨c₀, fun M hM hz hv θ hθ hle => ?_⟩
    obtain ⟨θ', h1, h2, h3⟩ := hred M θ hθ hle
    rw [← hc₀ M hM hz hv θ' h1 h2]
    exact integral_congr_ae (h3.mono fun ω hω => by simp only [hω])

/-- Any almost sure property may be assumed on the good set. -/
theorem Core.refine (h : Core P F X q w b G Wb e) (hw : w.legal) {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
    ∃ G' ⊆ G, Core P F X q w b G' Wb e ∧ ∀ ω ∈ G', p ω := by
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  refine ⟨G \ N, sdiff_subset, h.shrink hw sdiff_subset (h.Gm.diff hN2) ?_, fun ω hω => ?_⟩
  · rw [sdiff_eq, compl_inter, compl_compl]
    exact measure_union_null h.G0 hN3
  · by_contra hn; exact hω.2 (hN1 hn)

end IGBlueprint.Lib.N29_4Fin
