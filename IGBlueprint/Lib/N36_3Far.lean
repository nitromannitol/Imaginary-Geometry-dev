import IGBlueprint.Lib.N36_3Ergo
import IGBlueprint.Lib.N36_3Clock
import IGBlueprint.Lib.N36_3Pair
import IGBlueprint.Lib.N36_3Close
import IGBlueprint.Lib.N35_3InteriorGraph
import IGBlueprint.Lib.N35_3Fin

/-! Turns of either sense arbitrarily far out, after any initial excursion, for probes which are
independent of the bare field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib
open InteractingSLE InteractingSLE.Sec7.Lemma725RefFull InteractingSLE.Sec7.Dilation

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### The circle word of the bare tree -/

/-- The index of the force point. -/
def bj (K : ℝ) (u : ℂ) : (Word.bare.circular K u).Idx :=
  ⟨1, show 1 < (Word.bare.circular K u).data.length by simp [Word.circular, Word.bare]⟩

theorem bj_turns (K : ℝ) (u : ℂ) : (Word.bare.circular K u).turns (bj K u) = 0 := rfl

theorem bj_v (K : ℝ) (u : ℂ) : (Word.bare.circular K u).v (bj K u) = 2 * π := rfl

theorem bj_w (K : ℝ) (u : ℂ) : (Word.bare.circular K u).w = 2 * u.arg := by
  show 2 * (u - ((0 : ℝ) : ℂ)).arg = _
  rw [Complex.ofReal_zero, sub_zero]

theorem gapAt_bare (K : ℝ) (u : ℂ) (r : Radial) (t : ℝ≥0) :
    gapAt r 1 t = fullTurn - r.gap (Word.bare.circular K u) (bj K u) t := by
  have h : (Word.bare.circular K u).offset (bj K u) = 0 := by
    simp [CircleWord.offset, bj_turns]
  unfold gapAt Radial.gap
  rw [h]
  show r.W t + fullTurn - r.V 1 t = fullTurn - (r.V 1 t + 0 - r.W t)
  ring

theorem gap_bare_mem (K : ℝ) (u : ℂ) (r : Radial) (t : ℝ≥0)
    (h : gapAt r 1 t ∈ Ioo 0 fullTurn) :
    r.gap (Word.bare.circular K u) (bj K u) t ∈ Ioo 0 (2 * π) := by
  rw [gapAt_bare K u] at h
  have e : (fullTurn : ℝ) = 2 * π := rfl
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- At the start the force point is at twice the argument of the probe. -/
theorem gapAt_zero {K : ℝ} {u : ℂ} {r : Radial}
    (hg : GoodBranch (Word.bare.circular K u) (bj K u) r) : gapAt r 1 0 = 2 * u.arg := by
  have h : (Word.bare.circular K u).offset (bj K u) = 0 := by
    simp [CircleWord.offset, bj_turns]
  have h1 : r.gap (Word.bare.circular K u) (bj K u) 0 = fullTurn - 2 * u.arg := by
    unfold Radial.gap
    rw [h, hg.V0, hg.W0, bj_v, bj_w, add_zero]
    rfl
  rw [gapAt_bare K u, h1, sub_sub_cancel]

theorem gapAt_zero_mem {K : ℝ} {u : ℂ} (hu : 0 < u.im) {r : Radial}
    (hg : GoodBranch (Word.bare.circular K u) (bj K u) r) : gapAt r 1 0 ∈ Ioo 0 fullTurn := by
  have h1 : 0 < u.arg := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hu.le) fun e => ?_
    exact hu.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
  have h2 : u.arg < π := Complex.arg_lt_pi_iff.2 (Or.inr hu.ne')
  have e : (fullTurn : ℝ) = 2 * π := rfl
  rw [gapAt_zero hg]
  exact ⟨by linarith, by linarith⟩

theorem cis_start {K : ℝ} {u : ℂ} {r : Radial}
    (hg : GoodBranch (Word.bare.circular K u) (bj K u) r) :
    cis (r.W 0 + r.gap (Word.bare.circular K u) (bj K u) 0) = 1 := by
  have h : (Word.bare.circular K u).offset (bj K u) = 0 := by
    simp [CircleWord.offset, bj_turns]
  have e : r.W 0 + r.gap (Word.bare.circular K u) (bj K u) 0 = 2 * π := by
    unfold Radial.gap
    rw [h, hg.V0, bj_v]
    ring
  rw [e, cis_two_pi]

theorem ae_good_bare {K : ℝ} (hK4 : 4 < K) {u : ℂ} (hu : u ∈ QuantumZipper.H) :
    ∀ᵐ h ∂Word.bare.field K,
      GoodBranch (Word.bare.circular K u) (bj K u) (radialTarget K .bare u h) :=
  ae_goodBranch (by linarith) (N35_3.interiorGraph_of_branching hK4 (bare_branching K hK4) hu) _

/-! ### The tip does not come back to the starting point -/

theorem ae_pos_ne_origin {K : ℝ} (hK4 : 4 < K) (h35 : type_of% @IGBlueprint.Lib.N35_3.n35_3) {u : ℂ}
    (hu : u ∈ QuantumZipper.H) :
    ∀ᵐ h ∂Word.bare.field K, ∀ T : ℝ≥0, 0 < T →
      (∀ s < T, gapAt (radialTarget K .bare u h) 1 s ∈ Ioo 0 fullTurn) →
      pos K .bare h u T ≠ pt 0 := by
  have hK0 : 0 < K := by linarith
  have hw : Word.bare.ordered := N4_6.ready_bare.1
  have h1 := h35 K .bare hK4 (bare_branching K hK4) _ _ _ _ N7_4.stripChart_exchange
  have hG := h1.1
  have hlaw : (Word.bare.field K).map (graphPath K .bare) = chordal K .bare := by
    rw [← N4_1.paired_snd' hK0 hw, Measure.map_map hG.1 measurable_snd,
      ← N4_5ZT.paired_fst hK0 hw]
    exact Measure.map_congr hG.2
  have hc := chordal_bare_origin hK0
  rw [← hlaw] at hc
  have huc : (pt u : Sph) ∈ closure half := subset_closure (mem_image_of_mem _ hu)
  have hne : (pole : Sph) ≠ pt u := (OnePoint.coe_ne_infty _).symm
  have hA := h1.2.2.2 (pt u) huc pole pole_mem_closure_half hne
  filter_upwards [ae_of_ae_map hG.1.aemeasurable hc, hA, ae_good_bare hK4 hu] with h hc hA hg
  intro T hT hX
  exact pos_ne_origin (show 0 < u.im from hu) (bj_turns K u) (bj_v K u) hg hT
    (fun s hs => gap_bare_mem K u _ s (hX s hs)) hc.1 hc.2 hA

/-! ### Far turns of one sense occur with positive probability -/

theorem not_killed_of_legal {a : CircleWord} (h : a.legal) : ¬a.killed := by
  have k0 : a.atGap 0 = ∑ i : a.Idx, if a.gap i ≤ 0 then a.ρ i else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 := (h.1.2 i).1
    by_cases e : a.gap i = 0
    · rw [if_pos e, if_pos e.le]
    · rw [if_neg e, if_neg (fun hc => e (le_antisymm hc h0))]
  have k1 : a.atGap (2 * π) = ∑ i : a.Idx, if 2 * π ≤ a.gap i then a.ρ i else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := (h.1.2 i).2
    by_cases e : a.gap i = 2 * π
    · rw [if_pos e, if_pos e.ge]
    · rw [if_neg e, if_neg (fun hc => e (le_antisymm h1 hc))]
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  rintro (hk | hk)
  · have := (h.2 0 ⟨le_rfl, show (0 : ℝ) ≤ fullTurn from h2π⟩).1
    rw [← k0] at this
    linarith
  · have := (h.2 (2 * π) ⟨h2π, show (2 * π : ℝ) ≤ fullTurn from le_rfl⟩).2
    rw [← k1] at this
    linarith

theorem far_pos {K : ℝ} (hK4 : 4 < K) (hK8 : K < 8) (h35 : type_of% @IGBlueprint.Lib.N35_3.n35_3) {α : ℝ}
    (hα : α = 0 ∨ α = fullTurn) :
    ∃ m : ℕ, (Word.bare.field K) {h | FarAt K (upI 0) (2 ^ 0 / ((m : ℝ) + 1)) α h} ≠ 0 := by
  have hK0 : 0 < K := by linarith
  set ν := Word.bare.field K with hν
  have : IsProbabilityMeasure ν := N7_3Base.isProbabilityMeasure_word_field hK0 _
  have hI : Complex.I ∈ QuantumZipper.H := show (0 : ℝ) < Complex.I.im by simp
  have hI' : 0 < Complex.I.im := hI
  have hG := N35_3.interiorGraph_of_branching hK4 (bare_branching K hK4) hI
  have hlaw := radialTarget_law hK0 hG
  set Λ := radial K 0 (Word.bare.circular K Complex.I) with hΛ
  set gm : Radial → (ℝ≥0 → ℝ) := fun r t => gapAt r 1 t with hgm
  have hgmm : Measurable gm := measurable_pi_iff.2 fun s =>
    (((measurable_pi_apply s).comp N20_1T.measurable_W).add measurable_const).sub
      (RadTransfer.measurable_V 1 s)
  set gp : HField → (ℝ≥0 → ℝ) := fun h => gm (radialTarget K .bare Complex.I h) with hgp
  have hgpm : AEMeasurable gp ν := hgmm.comp_aemeasurable hlaw.1
  have hmapgp : ν.map gp = Λ.map gm := by
    rw [← hlaw.2, AEMeasurable.map_map_of_aemeasurable hgmm.aemeasurable hlaw.1]
    rfl
  -- the law of the gap is symmetric
  have hsym : Λ.map gm = Λ.map (fun r t => fullTurn - gm r t) := by
    have hleg : (oppWord (Word.bare.balance K)).legal := circular_bare_I K ▸ hG.1
    have h1 := oppWord_gap_symm hK0 hleg.1 (not_killed_of_legal hleg) (1 : Fin 3) (by decide)
    have e : ∀ (r : Radial) (t : ℝ≥0), gm r t =
        fullTurn - r.gap (oppWord (Word.bare.balance K)) (1 : Fin 3) t := by
      intro r t
      have h0 := opp_offset (ρ := Word.bare.balance K) 1
      show r.W t + fullTurn - r.V 1 t = fullTurn -
        (r.V 1 t + (oppWord (Word.bare.balance K)).offset (1 : Fin 3) - r.W t)
      rw [h0]; ring
    have e1 : gm = fun r t => 2 * π - r.gap (oppWord (Word.bare.balance K)) (1 : Fin 3) t := by
      funext r t; exact e r t
    have e2 : (fun (r : Radial) t => fullTurn - gm r t) =
        fun r => r.gap (oppWord (Word.bare.balance K)) (1 : Fin 3) := by
      funext r t
      rw [e r t, sub_sub_cancel]
    rw [hΛ, circular_bare_I K, e2, e1]
    exact h1.symm
  have hΛsym : ∀ β : ℝ, (ν.map gp) (endSet β) = (ν.map gp) (endSet (fullTurn - β)) := by
    intro β
    have hm2 : Measurable fun (g : ℝ≥0 → ℝ) t => fullTurn - g t :=
      measurable_pi_iff.2 fun t => measurable_const.sub (measurable_pi_apply t)
    conv_lhs => rw [hmapgp, hsym]
    rw [show (fun (r : Radial) t => fullTurn - gm r t) =
        (fun (g : ℝ≥0 → ℝ) t => fullTurn - g t) ∘ gm from rfl, ← Measure.map_map hm2 hgmm,
      Measure.map_apply hm2 (measurableSet_endSet β), preimage_endSet, ← hmapgp]
  -- the path, almost surely
  have hz : ∀ᵐ h ∂ν, Continuous (gp h) ∧ (∀ s, gp h s ∈ Icc 0 fullTurn) ∧
      gp h 0 ∈ Ioo 0 fullTurn ∧ (∃ t, gp h t = 0 ∨ gp h t = fullTurn) := by
    filter_upwards [bare_gap_returns hK4 hK8 (fun _ => Complex.I) (fun _ => hG), ae_code_bare hK4 hI,
      ae_good_bare hK4 hI] with h h1 h2 h3
    obtain ⟨t, -, ht⟩ := (h1 0).2 0
    exact ⟨(h1 0).1, (gap_regular h2.2.2).2, gapAt_zero_mem hI' h3, t, ht⟩
  have h2π : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have hcover : ∀ᵐ h ∂ν, gp h ∈ endSet 0 ∨ gp h ∈ endSet fullTurn := by
    filter_upwards [hz] with h ⟨hc, hr, h0, t, ht⟩
    set Z : Set ℝ≥0 := {x | gp h x = 0 ∨ gp h x = fullTurn} with hZ
    have hZc : IsClosed Z :=
      (isClosed_eq hc continuous_const).union (isClosed_eq hc continuous_const)
    have hτ : sInf Z ∈ Z := hZc.csInf_mem ⟨t, ht⟩ (OrderBot.bddBelow Z)
    have hint : ∀ x < sInf Z, gp h x ∈ Ioo 0 fullTurn := fun x hx => by
      have hxZ : x ∉ Z := notMem_of_lt_csInf hx (OrderBot.bddBelow Z)
      exact ⟨lt_of_le_of_ne (hr x).1 fun e => hxZ (Or.inl e.symm),
        lt_of_le_of_ne (hr x).2 fun e => hxZ (Or.inr e)⟩
    rcases hτ with h' | h'
    · exact Or.inl (mem_endSet_of_end hc (Or.inl rfl) hint h')
    · exact Or.inr (mem_endSet_of_end hc (Or.inr rfl) hint h')
  have hpre : ∀ β : ℝ, ν (gp ⁻¹' endSet β) = (ν.map gp) (endSet β) := fun β =>
    (Measure.map_apply_of_aemeasurable hgpm (measurableSet_endSet β)).symm
  have hpos : ν (gp ⁻¹' endSet α) ≠ 0 := by
    intro h0
    have h1 : ν (gp ⁻¹' endSet (fullTurn - α)) = 0 := by rw [hpre, ← hΛsym, ← hpre, h0]
    have h3 : ν (gp ⁻¹' endSet 0) = 0 ∧ ν (gp ⁻¹' endSet fullTurn) = 0 := by
      rcases hα with e | e
      · rw [e, sub_zero] at h1; rw [e] at h0; exact ⟨h0, h1⟩
      · rw [e, sub_self] at h1; rw [e] at h0; exact ⟨h1, h0⟩
    have h4 : ∀ᵐ h ∂ν, False := by
      filter_upwards [hcover, measure_eq_zero_iff_ae_notMem.1 h3.1,
        measure_eq_zero_iff_ae_notMem.1 h3.2] with h h5 h6 h7
      exact h5.elim h6 h7
    obtain ⟨x, hx⟩ := h4.exists
    exact hx
  -- such a turn ends away from the starting point
  have hsub : ∀ᵐ h ∂ν, h ∈ gp ⁻¹' endSet α →
      h ∈ ⋃ m : ℕ, {h | FarAt K (upI 0) (2 ^ 0 / ((m : ℝ) + 1)) α h} := by
    filter_upwards [hz, ae_pos_ne_origin hK4 h35 hI, ae_code_bare hK4 hI]
      with h ⟨hc, hr, h0, _⟩ hne hcode hmem
    obtain ⟨τ, hint, hτ⟩ := end_of_mem_endSet hc hr hα hmem
    have hτ0 : 0 < τ := by
      refine pos_iff_ne_zero.2 fun e => ?_
      rw [e] at hτ
      rcases hα with h' | h' <;> rw [hτ, h'] at h0
      exacts [lt_irrefl _ h0.1, lt_irrefl _ h0.2]
    have h1 := hne τ hτ0 hint
    set a := (radialTarget K .bare Complex.I h).tip τ with ha
    have h2 : 0 < ‖Complex.I - a * star Complex.I‖ := by
      refine norm_pos_iff.2 fun e => h1 ?_
      show diskToHalf Complex.I (pt a) = pt 0
      exact (diskToHalf_eq_pt_iff hI).2 (by rw [e, zero_mul])
    have h3 : (0 : ℝ) < ‖1 - a‖ + 1 := by positivity
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos h2 h3)
    have hint' : ∀ s < τ, gapAt (radialTarget K Word.bare (upI 0) h) 1 s ∈ Ioo 0 fullTurn := by
      rw [upI_zero]; exact hint
    have hτ' : gapAt (radialTarget K Word.bare (upI 0) h) 1 τ = α := by
      rw [upI_zero]; exact hτ
    refine mem_iUnion.2 ⟨m, τ, hint', hτ', ?_⟩
    rw [upI_zero, pow_zero, ← ha]
    rw [lt_div_iff₀ h3] at hm
    have h4 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    nlinarith
  by_contra hcon
  push_neg at hcon
  have h1 : ν (⋃ m : ℕ, {h | FarAt K (upI 0) (2 ^ 0 / ((m : ℝ) + 1)) α h}) = 0 :=
    measure_iUnion_null hcon
  refine hpos (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [hsub, measure_eq_zero_iff_ae_notMem.1 h1] with h h2 h3 h4
  exact h3 (h2 h4)

/-! ### Far turns of one sense occur at infinitely many scales -/

theorem ae_far {K : ℝ} (hK4 : 4 < K) (hK8 : K < 8) (h35 : type_of% @IGBlueprint.Lib.N35_3.n35_3) {α : ℝ}
    (hα : α = 0 ∨ α = fullTurn) :
    ∃ m : ℕ, ∀ᵐ h ∂Word.bare.field K, ∀ N : ℕ, ∃ n ≥ N,
      FarAt K (upI n) (2 ^ n / ((m : ℝ) + 1)) α h := by
  have hK0 : 0 < K := by linarith
  obtain ⟨m, hm⟩ := far_pos hK4 hK8 h35 hα
  refine ⟨m, ?_⟩
  set ν := Word.bare.field K with hν
  have : IsProbabilityMeasure ν := N7_3Base.isProbabilityMeasure_word_field hK0 _
  set T := dilField (two_pos : (0 : ℝ) < 2) with hT
  have hTm : Measurable T := measurable_dilField _
  have hmp : MeasurePreserving T ν ν := ⟨hTm, (bare_mixing hK0).1.2⟩
  set B : ℕ → Set HField := fun n => {h | FarAt K (upI n) (2 ^ n / ((m : ℝ) + 1)) α h} with hBd
  have hB (n : ℕ) : NullMeasurableSet (B n) ν := nullMeasurable_farAt hK4 (upI_mem n) _ _
  have hstep (n : ℕ) (h : HField) : T h ∈ B (n + 1) ↔ h ∈ B n := by
    have e : (2 : ℝ) ^ (n + 1) / ((m : ℝ) + 1) = 2 * (2 ^ n / ((m : ℝ) + 1)) := by
      rw [pow_succ]; ring
    show FarAt K (upI (n + 1)) (2 ^ (n + 1) / ((m : ℝ) + 1)) α (T h) ↔ _
    rw [e]
    exact farAt_dilate K n _ α h
  have hshift : ∀ (S : ℕ → Set HField) (g : HField → HField),
      (∀ n h, g h ∈ S (n + 1) ↔ h ∈ S n) → ∀ h,
      (∀ N, ∃ n ≥ N, g h ∈ S n) ↔ ∀ N, ∃ n ≥ N, h ∈ S n := by
    intro S g hg h
    constructor
    · intro H N
      obtain ⟨n, hn, h1⟩ := H (N + 1)
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact ⟨k, by omega, (hg k h).1 h1⟩
    · intro H N
      obtain ⟨n, hn, h1⟩ := H N
      exact ⟨n + 1, by omega, (hg n h).2 h1⟩
  have hν_eq (n : ℕ) : ν (B n) = ν (B 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : T ⁻¹' B (n + 1) = B n := Set.ext fun h => hstep n h
      rw [← ih, ← e]
      exact (hmp.measure_preimage (hB (n + 1))).symm
  set E : Set HField := {h | ∀ N, ∃ n ≥ N, h ∈ B n} with hE
  have hinv (h : HField) : T h ∈ E ↔ h ∈ E := hshift B T hstep h
  set C : ℕ → Set HField := fun N => ⋃ n, ⋃ (_ : N ≤ n), B n with hC
  have hEC : E = ⋂ N, C N := by
    ext h
    simp only [hE, hC, mem_setOf_eq, mem_iInter, mem_iUnion, exists_prop, ge_iff_le]
  have hCn (N : ℕ) : NullMeasurableSet (C N) ν :=
    NullMeasurableSet.iUnion fun n => NullMeasurableSet.iUnion fun _ => hB n
  have hEn : NullMeasurableSet E ν := hEC ▸ NullMeasurableSet.iInter hCn
  have hEpos : ν (B 0) ≤ ν E := by
    have h1 : Antitone C := fun a b hab h hh => by
      simp only [hC, mem_iUnion, exists_prop] at hh ⊢
      obtain ⟨n, hn, h2⟩ := hh
      exact ⟨n, hab.trans hn, h2⟩
    rw [hEC]
    refine ge_of_tendsto (tendsto_measure_iInter_atTop hCn h1 ⟨0, measure_ne_top _ _⟩)
      (Eventually.of_forall fun N => ?_)
    rw [← hν_eq N]
    exact measure_mono fun h hh => mem_iUnion.2 ⟨N, mem_iUnion.2 ⟨le_rfl, hh⟩⟩
  obtain ⟨E1, -, hE1m, hE1e⟩ := hEn.exists_measurable_subset_ae_eq
  set F : Set HField := {h | ∀ N, ∃ n ≥ N, T^[n] h ∈ E1} with hF
  have hFm : MeasurableSet F := by
    refine measurableSet_setOf.2 (Measurable.forall fun N => Measurable.exists fun n => ?_)
    exact Measurable.and measurable_const
      (measurableSet_setOf.1 (hE1m.preimage (hTm.iterate n)))
  have hFinv : T ⁻¹' F = F := by
    refine Set.ext fun h => ?_
    change (∀ N, ∃ n ≥ N, T^[n] (T h) ∈ E1) ↔ ∀ N, ∃ n ≥ N, T^[n] h ∈ E1
    constructor
    · intro H N
      obtain ⟨n, hn, h1⟩ := H N
      exact ⟨n + 1, by omega, h1⟩
    · intro H N
      obtain ⟨n, hn, h1⟩ := H (N + 1)
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact ⟨k, by omega, h1⟩
  have hit (n : ℕ) (h : HField) : T^[n] h ∈ E ↔ h ∈ E := by
    induction n generalizing h with
    | zero => rfl
    | succ n ih => exact (ih (T h)).trans (hinv h)
  have hae : ∀ᵐ h ∂ν, ∀ n, T^[n] h ∈ E1 ↔ h ∈ E := by
    refine ae_all_iff.2 fun n => ?_
    have h1 := (hmp.iterate n).quasiMeasurePreserving.preimage_ae_eq hE1e
    filter_upwards [Filter.eventuallyEq_set.1 h1] with h hh
    exact (show T^[n] h ∈ E1 ↔ T^[n] h ∈ E from hh).trans (hit n h)
  have hFE : F =ᵐ[ν] E := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [hae] with h hh
    constructor
    · intro H
      obtain ⟨n, -, hn⟩ := H 0
      exact (hh n).1 hn
    · intro H N
      exact ⟨N, le_rfl, (hh N).2 H⟩
  have hE1 : ν E = 1 := by
    rw [← measure_congr hFE]
    refine (bare_zero_one hK0 hFm hFinv).resolve_left fun h0 => hm ?_
    exact le_antisymm (hEpos.trans_eq (by rw [← measure_congr hFE]; exact h0)) zero_le
  have h1 : ν Eᶜ = 0 := (prob_compl_eq_zero_iff₀ hEn).2 hE1
  exact ae_iff.2 h1

/-! ### Probes which are independent of the field -/

/-- Pair agreement at a random pair of probes. -/
theorem ae_random_pair {K : ℝ} (hK : 4 < K)
    (hpair : ∀ u v : ℂ, u ∈ QuantumZipper.H → v ∈ QuantumZipper.H → u ≠ v →
      ∀ᵐ h ∂Word.bare.field K, PairAgree K .bare 1 h u v)
    {R : Type} [MeasurableSpace R] (μ : Measure R) [IsProbabilityMeasure μ]
    (a b : R → QuantumZipper.H) (ha : Measurable a) (hb : Measurable b) :
    ∀ᵐ p ∂μ.prod (Word.bare.field K),
      (radialTarget K .bare (a p.1).1 p.2).life = ⊤ →
      (radialTarget K .bare (a p.1).1 p.2).valid →
      (radialTarget K .bare (b p.1).1 p.2).life = ⊤ →
      (radialTarget K .bare (b p.1).1 p.2).valid →
      PairAgree K .bare 1 p.2 (a p.1).1 (b p.1).1 := by
  have hK0 : 0 < K := by linarith
  have : IsProbabilityMeasure (Word.bare.field K) :=
    N7_3Base.isProbabilityMeasure_word_field hK0 _
  have : PolishSpace IGBlueprint.H := isOpenH.polishSpace
  set ν := Word.bare.field K with hν
  have hbm := measurable_branch_bare K hK0
  obtain ⟨Φ, hΦm, hΦ⟩ := exists_codes hK
  have hg (c : R → QuantumZipper.H) (hc : Measurable c) :
      ∀ᵐ p ∂μ.prod ν, radialTarget K .bare (c p.1).1 p.2 ∈ gapSet := by
    have hm : MeasurableSet {p : R × HField | radialTarget K .bare (c p.1).1 p.2 ∈ gapSet} :=
      (hbm.comp ((hc.comp measurable_fst).prodMk measurable_snd)) measurableSet_gapSet
    refine (Measure.ae_prod_iff_ae_ae hm).2 (Eventually.of_forall fun r => ?_)
    filter_upwards [ae_code_bare hK (c r).2] with h hh using hh.2.2
  set Ψ : R × HField → Code × Code := fun p => (Φ (a p.1, p.2), Φ (b p.1, p.2)) with hΨ
  have hΨm : Measurable Ψ :=
    (hΦm.comp ((ha.comp measurable_fst).prodMk measurable_snd)).prodMk
      (hΦm.comp ((hb.comp measurable_fst).prodMk measurable_snd))
  set S : Set (Code × Code) := {x | x.1.1.1 ≠ x.2.1.1 → PA x} with hS
  set ρ := (μ.prod ν).map Ψ with hρ
  have hSn : NullMeasurableSet Sᶜ ρ := (nullMeasurableSet_of_analytic ρ analytic_pa).compl
  obtain ⟨T, hTS, hTm, hTe⟩ := hSn.exists_measurable_subset_ae_eq
  have h0 : ρ T = 0 := by
    rw [hρ, Measure.map_apply hΨm hTm, Measure.measure_prod_null (hΨm hTm)]
    refine Eventually.of_forall fun r => ?_
    have hp : ∀ᵐ h ∂ν, (a r).1 ≠ (b r).1 → PairAgree K .bare 1 h (a r).1 (b r).1 := by
      by_cases hne : (a r).1 = (b r).1
      · exact Eventually.of_forall fun h hc => absurd hne hc
      · filter_upwards [hpair _ _ (a r).2 (b r).2 hne] with h hh _ using hh
    have hae : ∀ᵐ h ∂ν, Ψ (r, h) ∈ S := by
      filter_upwards [ae_code_bare hK (a r).2, ae_code_bare hK (b r).2, hp]
        with h h1 h2 h3 hne
      have c1 := hΦ (a r) h h1.1 h1.2.1 h1.2.2
      have c2 := hΦ (b r) h h2.1 h2.2.1 h2.2.2
      have hne' : (a r).1 ≠ (b r).1 := fun e => hne (by
        show (Φ (a r, h)).1.1 = (Φ (b r, h)).1.1
        rw [c1.1, c2.1]; exact e)
      exact PA_of_pairAgree (a r).2 (b r).2 c1 c2 (h3 hne')
    exact measure_mono_null (fun h hh => hTS hh) (ae_iff.1 hae)
  have h1 : ∀ᵐ x ∂ρ, x ∈ S := by
    rw [ae_iff]
    exact (measure_congr hTe).symm.trans h0
  filter_upwards [hg a ha, hg b hb, ae_of_ae_map hΨm.aemeasurable h1] with p h2 h3 h4
  intro l1 v1 l2 v2
  by_cases hne : (a p.1).1 = (b p.1).1
  · rw [hne]
    exact pairAgree_self K .bare 1 p.2 _
  · have c1 := hΦ (a p.1) p.2 l1 v1 h2
    have c2 := hΦ (b p.1) p.2 l2 v2 h3
    have e1 : (Φ (a p.1, p.2)).1.1 = (a p.1).1 := c1.1
    have e2 : (Φ (b p.1, p.2)).1.1 = (b p.1).1 := c2.1
    exact pairAgree_of_PA (a p.1).2 (b p.1).2 c1 c2
      (h4 (show (Φ (a p.1, p.2)).1.1 ≠ (Φ (b p.1, p.2)).1.1 by rw [e1, e2]; exact hne))

/-! ### The turns -/

/-- The fixed probes, dense in the half plane. -/
def dp (i : ℚ × ℚ) : ℂ := if 0 < (i.2 : ℝ) then ⟨i.1, i.2⟩ else Complex.I

theorem dp_mem (i : ℚ × ℚ) : dp i ∈ QuantumZipper.H := by
  show 0 < (dp i).im
  unfold dp
  split_ifs with h
  exacts [h, by simp]

theorem dp_upI (n : ℕ) : dp (0, 2 ^ n) = upI n := by
  have h : (0 : ℝ) < ((2 ^ n : ℚ) : ℝ) := by push_cast; positivity
  rw [dp, if_pos h]
  apply Complex.ext
  · simp [upI, ← Complex.ofReal_pow]
  · rw [upI_im]; push_cast; rfl

theorem exists_dp {V : Set ℂ} (hV : IsOpen V) (hne : V.Nonempty)
    (hH : V ⊆ {z : ℂ | 0 < z.im}) : ∃ i, dp i ∈ V := by
  have h1 : DenseRange fun i : ℚ × ℚ => Complex.equivRealProdCLM.symm ((i.1 : ℝ), (i.2 : ℝ)) :=
    Complex.equivRealProdCLM.symm.surjective.denseRange.comp
      (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
      Complex.equivRealProdCLM.symm.continuous
  obtain ⟨i, hi⟩ := h1.exists_mem_open hV hne
  have h2 : 0 < (i.2 : ℝ) := by
    have := hH hi
    rwa [mem_setOf_eq, show (Complex.equivRealProdCLM.symm ((i.1 : ℝ), (i.2 : ℝ))).im =
      (i.2 : ℝ) from rfl] at this
  refine ⟨i, ?_⟩
  rw [dp, if_pos h2]
  exact hi

/-- The part of the half plane far from the origin is connected. -/
theorem isPreconnected_far {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected {z : ℂ | 0 < z.im ∧ R < ‖z‖} := by
  set f : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) with hf
  have e : {z : ℂ | 0 < z.im ∧ R < ‖z‖} = f '' (Ioi R ×ˢ Ioo 0 π) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(‖z‖, z.arg), ⟨h2, ?_, ?_⟩, Complex.norm_mul_exp_arg_mul_I z⟩
      · refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun e => ?_
        exact h1.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
      · exact Complex.arg_lt_pi_iff.2 (Or.inr h1.ne')
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      have hx0 : 0 < x := lt_of_le_of_lt hR hx
      refine ⟨?_, ?_⟩
      · show 0 < ((x : ℂ) * Complex.exp ((y : ℂ) * Complex.I)).im
        rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        exact mul_pos hx0 (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2)
      · show R < ‖(x : ℂ) * Complex.exp ((y : ℂ) * Complex.I)‖
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hx0.le]
        exact hx
  rw [e]
  exact (isPreconnected_Ioi.prod isPreconnected_Ioo).image f (by fun_prop : Continuous f).continuousOn

/-- A compact arc avoiding `pole` is bounded. -/
theorem exists_bound_of_pole {S : Set Sph} (hS : IsCompact S) (hp : pole ∉ S) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z : ℂ, pt z ∈ S → ‖z‖ ≤ R := by
  have h1 : IsCompact (pt ⁻¹' S) := by
    refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.isCompact_preimage' hS fun x hx => ?_
    induction x using OnePoint.rec with
    | infty => exact absurd hx hp
    | coe z => exact mem_range_self z
  obtain ⟨R, hR⟩ := h1.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun z hz => ?_⟩
  have := hR hz
  rw [mem_closedBall, dist_zero_right] at this
  exact this.trans (le_max_left _ _)

/-- The branches to the fixed probes and to the seeds, on one good field. -/
structure FarGood (K : ℝ) (h : HField) (y : SeedList) : Prop where
  hy : inHalf y
  reg : ∀ q, (radialTarget K .bare (y q) h).life = ⊤ ∧ (radialTarget K .bare (y q) h).valid
  good : ∀ i, GoodBranch (Word.bare.circular K (dp i)) (bj K (dp i))
    (radialTarget K .bare (dp i) h)
  dd : ∀ i j, PairAgree K .bare 1 h (dp i) (dp j)
  yd : ∀ q i, PairAgree K .bare 1 h (y q) (dp i)
  dy : ∀ i q, PairAgree K .bare 1 h (dp i) (y q)

theorem farTurns_of_good {K : ℝ} {h : HField} {y : SeedList} (hg : FarGood K h y)
    (hfar : ∀ α : ℝ, α = 0 ∨ α = fullTurn → ∃ m : ℕ, ∀ N : ℕ, ∃ n ≥ N,
      FarAt K (upI n) (2 ^ n / ((m : ℝ) + 1)) α h) : FarTurns K h y := by
  intro m τm hint hpole α hα N
  have hym : y m ∈ QuantumZipper.H := hg.hy.1.1 (mem_range_self m)
  have hym' : 0 < (y m).im := hym
  obtain ⟨hl, hv⟩ := hg.reg m
  set r := radialTarget K .bare (y m) h with hr
  have hposc : Continuous (pos K .bare h (y m)) :=
    (N59_2.diskToHalf_continuous hym').comp (OnePoint.continuous_coe.comp (continuous_tip hl hv))
  -- the seed stays off its own branch
  have hymP : ∀ t, pt (y m) ∉ pos K .bare h (y m) '' Icc 0 t := by
    rintro t ⟨s, hs, e⟩
    change diskToHalf (y m) (pt (r.tip s)) = pt (y m) at e
    rw [← diskToHalf_pt_zero (y m)] at e
    have h0 : r.tip s = 0 := diskToHalf_pt_inj hym' e
    obtain ⟨-, -, hbij, -, -, hU⟩ := hv.2 s (by rw [hl]; exact ENNReal.coe_lt_top)
    have h1 := hbij.mapsTo (show (0 : ℂ) ∈ IGBlueprint.D by simp [IGBlueprint.D])
    rw [hU] at h1
    have h2 : (0 : ℂ) ∈ IGBlueprint.D \ radialTip r.W '' Icc 0 s := by
      by_contra h3
      rw [connectedComponentIn_eq_empty h3] at h1
      exact h1
    exact h2.2 ⟨s, ⟨bot_le, le_rfl⟩, h0⟩
  -- fixed probes follow the excursion
  have hfollow : ∀ t : ℝ≥0, t < τm ∨ t = 0 → ∀ i,
      pt (dp i) ∈ connectedComponentIn (half \ pos K .bare h (y m) '' Icc 0 t) (pt (y m)) →
      ∃ σ : ℝ≥0 → ℝ≥0, ContinuousOn σ (Icc 0 t) ∧ MonotoneOn σ (Icc 0 t) ∧ σ 0 = 0 ∧
        (∀ s ≤ t, pos K .bare h (y m) s = pos K .bare h (dp i) (σ s)) ∧
        (∀ s ≤ σ t, gapAt (radialTarget K .bare (dp i) h) 1 s ∈ Ioo 0 fullTurn) ∧
        ∀ s ≤ σ t, pos K .bare h (dp i) s ≠ pole := by
    intro t ht i hi
    obtain ⟨σ, hσc, hσm, hσ0, hσ⟩ := hg.yd m i t hi
    have hd : 0 < (dp i).im := dp_mem i
    have hgd := hg.good i
    have hint' : ∀ s ≤ σ t, gapAt (radialTarget K .bare (dp i) h) 1 s ∈ Ioo 0 fullTurn := by
      intro s hs
      rcases ht with ht | ht
      · have h1 : s ∈ Icc (σ 0) (σ t) := ⟨by rw [hσ0]; exact zero_le, hs⟩
        obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ t) hσc h1
        exact (hσ x hx.2).2.2.2.1 (hint x (hx.2.trans_lt ht))
      · subst ht
        rw [hσ0] at hs
        rw [nonpos_iff_eq_zero.1 hs]
        exact gapAt_zero_mem hd hgd
    refine ⟨σ, hσc, hσm, hσ0, fun s hs => (hσ s hs).1, hint', fun s hs e => ?_⟩
    have h1 := (force_point (bj_turns K (dp i)) hgd (cis_start hgd) s fun x hx =>
      gap_bare_mem K (dp i) _ x (hint' x (hx.trans hs))).1
    change diskToHalf (dp i) (pt ((radialTarget K .bare (dp i) h).tip s)) = pole at e
    rw [diskToHalf_pt, if_neg h1] at e
    exact OnePoint.coe_ne_infty _ e
  -- the excursion avoids `pole`
  have hP : pole ∉ pos K .bare h (y m) '' Icc 0 τm := by
    rintro ⟨s, hs, e⟩
    rcases hs.2.eq_or_lt with h1 | h1
    · exact hpole (h1 ▸ e)
    have hmem : pt (y m) ∈ half \ pos K .bare h (y m) '' Icc 0 s :=
      ⟨mem_image_of_mem pt hym, hymP s⟩
    have hmemS : y m ∈ {z : ℂ | 0 < z.im ∧ pt z ∉ pos K .bare h (y m) '' Icc 0 s} :=
      ⟨hym, hymP s⟩
    have hSo : IsOpen {z : ℂ | 0 < z.im ∧ pt z ∉ pos K .bare h (y m) '' Icc 0 s} :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        ((isCompact_Icc.image hposc).isClosed.isOpen_compl.preimage OnePoint.continuous_coe)
    obtain ⟨i, hi⟩ := exists_dp (hSo.connectedComponentIn (x := y m))
      ⟨y m, mem_connectedComponentIn hmemS⟩
      fun z hz => (connectedComponentIn_subset _ _ hz).1
    have hi' : pt (dp i) ∈ connectedComponentIn (half \ pos K .bare h (y m) '' Icc 0 s) (pt (y m)) := by
      rw [half_diff_eq, cc_image_pt hmemS]
      exact mem_image_of_mem _ hi
    obtain ⟨σ, -, -, -, he, -, hnp⟩ := hfollow s (Or.inl h1) i hi'
    exact hnp (σ s) le_rfl ((he s le_rfl).symm.trans e)
  obtain ⟨R, hR0, hR⟩ := exists_bound_of_pole (isCompact_Icc.image hposc) hP
  set F : Set ℂ := {z : ℂ | 0 < z.im ∧ R < ‖z‖} with hF
  have hFS : ∀ t ≤ τm, F ⊆ {z : ℂ | 0 < z.im ∧ pt z ∉ pos K .bare h (y m) '' Icc 0 t} := by
    intro t ht z hz
    refine ⟨hz.1, fun hc => ?_⟩
    have h1 : pt z ∈ pos K .bare h (y m) '' Icc 0 τm :=
      image_mono (Icc_subset_Icc le_rfl ht) hc
    exact (hR z h1).not_gt hz.2
  -- far fixed probes are not cut off by the excursion
  have hfarmem : ∀ t : ℝ≥0, t < τm ∨ t = 0 → t ≤ τm → ∀ n : ℕ, R < 2 ^ n →
      pt (upI n) ∈ connectedComponentIn (half \ pos K .bare h (y m) '' Icc 0 t) (pt (y m)) := by
    intro t ht htm n hn
    have hmemS : y m ∈ {z : ℂ | 0 < z.im ∧ pt z ∉ pos K .bare h (y m) '' Icc 0 t} :=
      ⟨hym, hymP t⟩
    rw [half_diff_eq, cc_image_pt hmemS]
    refine mem_image_of_mem _ ?_
    -- a point of the far part in the component of the seed, read from a fixed probe
    have hex : ∃ w ∈ F, w ∈ connectedComponentIn
        {z : ℂ | 0 < z.im ∧ pt z ∉ pos K .bare h (y m) '' Icc 0 t} (y m) := by
      have hSo : IsOpen {z : ℂ | 0 < z.im ∧ pt z ∉ pos K .bare h (y m) '' Icc 0 t} :=
        (isOpen_lt continuous_const Complex.continuous_im).inter
          ((isCompact_Icc.image hposc).isClosed.isOpen_compl.preimage OnePoint.continuous_coe)
      obtain ⟨i, hi⟩ := exists_dp (hSo.connectedComponentIn (x := y m))
        ⟨y m, mem_connectedComponentIn hmemS⟩
        fun z hz => (connectedComponentIn_subset _ _ hz).1
      have hi' : pt (dp i) ∈
          connectedComponentIn (half \ pos K .bare h (y m) '' Icc 0 t) (pt (y m)) := by
        rw [half_diff_eq, cc_image_pt hmemS]
        exact mem_image_of_mem _ hi
      obtain ⟨σ, hσc, hσm, hσ0, he, hint', -⟩ := hfollow t ht i hi'
      have hd : 0 < (dp i).im := dp_mem i
      have hgd := hg.good i
      set rd := radialTarget K .bare (dp i) h with hrd
      have h1 := (force_point (bj_turns K (dp i)) hgd (cis_start hgd) (σ t) fun x hx =>
        gap_bare_mem K (dp i) _ x (hint' x hx)).2
      have himg : pos K .bare h (dp i) '' Icc 0 (σ t) = pos K .bare h (y m) '' Icc 0 t := by
        apply Subset.antisymm
        · rintro _ ⟨x, hx, rfl⟩
          obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ t) hσc
            (show x ∈ Icc (σ 0) (σ t) from ⟨by rw [hσ0]; exact hx.1, hx.2⟩)
          exact ⟨z, hz, he z hz.2⟩
        · rintro _ ⟨x, hx, rfl⟩
          exact ⟨σ x, ⟨bot_le, hσm hx ⟨bot_le, le_rfl⟩ hx.2⟩, (he x hx.2).symm⟩
      have hxP : pt (dp i) ∉ pos K .bare h (y m) '' Icc 0 t :=
        ((connectedComponentIn_subset _ _ hi).2)
      have hcay := cay_domain hd (r := rd) (Pu := pos K .bare h (y m) '' Icc 0 t) (τ := σ t)
        himg hxP (hgd.domain (σ t))
      have hcc : connectedComponentIn
          {z : ℂ | 0 < z.im ∧ pt z ∉ pos K .bare h (y m) '' Icc 0 t} (dp i) =
          connectedComponentIn
          {z : ℂ | 0 < z.im ∧ pt z ∉ pos K .bare h (y m) '' Icc 0 t} (y m) :=
        (connectedComponentIn_eq hi).symm
      rw [hcc] at hcay
      set U := radialDomain rd.W (σ t) with hU
      have h1U : (1 : ℂ) ∉ U := fun hc => by
        have h2 := hcay.2 hc
        simp [IGBlueprint.D] at h2
      have : (𝓝[U] (1 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h1
      have hlarge : ∀ᶠ z in 𝓝[U] (1 : ℂ), R < ‖cay (dp i) z‖ := by
        have hn0 : (0 : ℝ) < ‖dp i - 1 * star (dp i)‖ := by
          refine norm_pos_iff.2 fun e => ?_
          have h2 := congrArg Complex.im e
          rw [one_mul, Complex.sub_im, Complex.zero_im] at h2
          change (dp i).im - -(dp i).im = 0 at h2
          linarith
        have h2 : ∀ᶠ z in 𝓝 (1 : ℂ), R * ‖1 - z‖ < ‖dp i - z * star (dp i)‖ := by
          refine Filter.Tendsto.eventually_lt
            ((continuous_const.mul (continuous_const.sub continuous_id).norm).tendsto (1 : ℂ))
            ((continuous_const.sub (continuous_id.mul continuous_const)).norm.tendsto (1 : ℂ)) ?_
          simpa using hn0
        filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z h3 h4
        have h5 : (0 : ℝ) < ‖1 - z‖ :=
          norm_pos_iff.2 (sub_ne_zero.2 fun e => h1U (e ▸ h4))
        unfold cay
        rw [norm_div, lt_div_iff₀ h5]
        exact h3
      obtain ⟨z, h3, h4⟩ := (hlarge.and self_mem_nhdsWithin).exists
      have h5 : cay (dp i) z ∈ connectedComponentIn
          {z : ℂ | 0 < z.im ∧ pt z ∉ pos K .bare h (y m) '' Icc 0 t} (y m) := by
        rw [← hcay.1]
        exact mem_image_of_mem _ h4
      exact ⟨cay (dp i) z, ⟨(connectedComponentIn_subset _ _ h5).1, h3⟩, h5⟩
    obtain ⟨w, hwF, hw⟩ := hex
    have h1 : upI n ∈ F := ⟨upI_mem n, by rw [norm_upI]; exact hn⟩
    have h2 := (isPreconnected_far hR0).subset_connectedComponentIn hwF (hFS t htm)
    rw [connectedComponentIn_eq hw]
    exact h2 h1
  -- a far turn of a high fixed probe
  obtain ⟨m', hm'⟩ := hfar α hα
  set M : ℝ := max R N with hM
  have hM0 : 0 ≤ M := hR0.trans (le_max_left _ _)
  obtain ⟨n, hn, τn, hint_n, hαn, hfn⟩ := hm' (⌈(M + 1) * ((m' : ℝ) + 1)⌉₊)
  have hm1 : (0 : ℝ) < (m' : ℝ) + 1 := by positivity
  have hbig : (M + 1) * ((m' : ℝ) + 1) ≤ 2 ^ n := by
    have h1 : (M + 1) * ((m' : ℝ) + 1) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn)
    exact h1.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
  have hr1 : M + 1 ≤ 2 ^ n / ((m' : ℝ) + 1) := (le_div_iff₀ hm1).2 hbig
  have hR2 : R < 2 ^ n := by
    have h1 : M + 1 ≤ (M + 1) * ((m' : ℝ) + 1) :=
      le_mul_of_one_le_right (by positivity) (by linarith [show (0 : ℝ) ≤ m' by positivity])
    linarith [le_max_left R (N : ℝ)]
  set un := upI n with hun
  have hdpn : dp (0, 2 ^ n) = un := dp_upI n
  have hun' : 0 < un.im := upI_mem n
  have hgn : GoodBranch (Word.bare.circular K un) (bj K un) (radialTarget K .bare un h) :=
    hdpn ▸ hg.good (0, 2 ^ n)
  set rn := radialTarget K .bare un h with hrn
  have hfar_n : pos K .bare h un τn ∉ pt '' closedBall 0 M := by
    rintro ⟨z, hz, e⟩
    change pt z = diskToHalf un (pt (rn.tip τn)) at e
    rw [diskToHalf_pt] at e
    split_ifs at e with h1
    · exact OnePoint.coe_ne_infty _ e
    have e' : z = cay un (rn.tip τn) := OnePoint.coe_injective e
    rw [mem_closedBall, dist_zero_right, e'] at hz
    have h2 : (0 : ℝ) < ‖1 - rn.tip τn‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h1))
    have h3 : 2 ^ n / ((m' : ℝ) + 1) < ‖cay un (rn.tip τn)‖ := by
      unfold cay
      rw [norm_div, lt_div_iff₀ h2]
      exact hfn
    linarith
  have hclos : pos K .bare h un τn ∈ closure half :=
    diskToHalf_mem hun' (norm_tip_le hgn.life hgn.valid τn)
  have hunc : Continuous (pos K .bare h un) :=
    (N59_2.diskToHalf_continuous hun').comp
      (OnePoint.continuous_coe.comp (continuous_tip hgn.life hgn.valid))
  have hαI : α ∉ Ioo 0 fullTurn := by
    rcases hα with e | e <;> rw [e]
    exacts [fun c => lt_irrefl _ c.1, fun c => lt_irrefl _ c.2]
  -- the clock from the seed to the high probe
  have hfol : ∀ t : ℝ≥0, t < τm ∨ t = 0 → t ≤ τm →
      ∃ σ : ℝ≥0 → ℝ≥0, ContinuousOn σ (Icc 0 t) ∧ MonotoneOn σ (Icc 0 t) ∧ σ 0 = 0 ∧
        (∀ s ≤ t, pos K .bare h (y m) s = pos K .bare h un (σ s)) ∧
        ∀ s ≤ t, (gapAt r 1 s ∈ Ioo 0 fullTurn ↔ gapAt rn 1 (σ s) ∈ Ioo 0 fullTurn) := by
    intro t ht htm
    have h1 := hg.yd m (0, 2 ^ n)
    rw [hdpn] at h1
    obtain ⟨σ, hσc, hσm, hσ0, hσ⟩ := h1 t (hfarmem t ht htm n hR2)
    exact ⟨σ, hσc, hσm, hσ0, fun s hs => (hσ s hs).1, fun s hs => (hσ s hs).2.2.2⟩
  have hρ1 : ∃ ρ : ℝ≥0 → ℝ≥0, ContinuousOn ρ (Icc 0 τm) ∧ MonotoneOn ρ (Icc 0 τm) ∧ ρ 0 = 0 ∧
      ρ τm ≤ τn ∧ ∀ s ≤ τm, pos K .bare h (y m) s = pos K .bare h un (ρ s) := by
    rcases eq_zero_or_pos (a := τm) with h0 | h0
    · obtain ⟨σ, -, -, hσ0, he, -⟩ := hfol 0 (Or.inr rfl) bot_le
      refine ⟨fun _ => 0, continuousOn_const, monotone_const.monotoneOn _, rfl, bot_le,
        fun s hs => ?_⟩
      have hs0 : s = 0 := nonpos_iff_eq_zero.1 (h0 ▸ hs)
      rw [hs0]
      have := he 0 le_rfl
      rwa [hσ0] at this
    · refine exists_clock_limit hposc hunc (fun s t hst => ?_) h0 fun t ht => ?_
      · obtain ⟨x, hx, hne⟩ := exPos_not_const hun' hgn s t hst
        exact ⟨x, hx, fun e => hne (congrArg exchange e)⟩
      obtain ⟨σ, hσc, hσm, hσ0, he, hcl⟩ := hfol t (Or.inl ht) ht.le
      refine ⟨σ, hσc, hσm, hσ0, ?_, he⟩
      by_contra hc
      push_neg at hc
      obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ t) hσc
        (show τn ∈ Icc (σ 0) (σ t) from ⟨by rw [hσ0]; exact zero_le, hc.le⟩)
      have h1 := (hcl x hx.2).1 (hint x (hx.2.trans_lt ht))
      rw [hxe, hαn] at h1
      exact hαI h1
  obtain ⟨ρ1, hρc, hρm, hρ0, hρC, hρe⟩ := hρ1
  -- a seed near the high probe
  have hunP : pt un ∉ pos K .bare h un '' Icc 0 τn := target_not_mem hun' hgn τn
  have hmemS : un ∈ {z : ℂ | 0 < z.im ∧ pt z ∉ pos K .bare h un '' Icc 0 τn} := ⟨hun', hunP⟩
  have hSo : IsOpen {z : ℂ | 0 < z.im ∧ pt z ∉ pos K .bare h un '' Icc 0 τn} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      ((isCompact_Icc.image hunc).isClosed.isOpen_compl.preimage OnePoint.continuous_coe)
  have hseed : ∃ q, y q ∈ connectedComponentIn
      {z : ℂ | 0 < z.im ∧ pt z ∉ pos K .bare h un '' Icc 0 τn} un := by
    have h1 : un ∈ closure (range y) := hg.hy.1.2 hun'
    obtain ⟨w, hw, q, rfl⟩ := mem_closure_iff.1 h1 _ (hSo.connectedComponentIn (x := un))
      (mem_connectedComponentIn hmemS)
    exact ⟨q, hw⟩
  obtain ⟨q, hq⟩ := hseed
  have hq' : pt (y q) ∈ connectedComponentIn (half \ pos K .bare h un '' Icc 0 τn) (pt un) := by
    rw [half_diff_eq, cc_image_pt hmemS]
    exact mem_image_of_mem _ hq
  have h2 := hg.dy (0, 2 ^ n) q
  rw [hdpn] at h2
  obtain ⟨σ, hσc, hσm, hσ0, hσ⟩ := h2 τn hq'
  have hρmaps : MapsTo ρ1 (Icc 0 τm) (Icc 0 τn) := fun s hs =>
    ⟨bot_le, (hρm hs ⟨bot_le, le_rfl⟩ hs.2).trans hρC⟩
  have hτmm : τm ∈ Icc 0 τm := ⟨bot_le, le_rfl⟩
  have hτnn : τn ∈ Icc 0 τn := ⟨bot_le, le_rfl⟩
  have heτ : pos K .bare h (y q) (σ τn) = pos K .bare h un τn := (hσ τn le_rfl).1.symm
  refine ⟨q, σ τn, σ ∘ ρ1, fun s hs => ?_, ?_, heτ ▸ hclos, fun hc => ?_, hσc.comp hρc hρmaps,
    hσm.comp hρm hρmaps, ?_, ?_, fun s hs => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ τn) hσc
      (show s ∈ Icc (σ 0) (σ τn) from ⟨by rw [hσ0]; exact zero_le, hs.le⟩)
    have hxn : x < τn := lt_of_le_of_ne hx.2 fun e => hs.ne (by rw [e])
    exact (hσ x hx.2).2.2.2.1 (hint_n x hxn)
  · have h3 := (hσ τn le_rfl).2
    rcases hα with e | e
    · rw [e] at hαn ⊢
      exact h3.1.1 hαn
    · rw [e] at hαn ⊢
      exact h3.2.1.1 hαn
  · rw [heτ] at hc
    exact hfar_n (image_mono (closedBall_subset_closedBall (le_max_right R (N : ℝ))) hc)
  · show σ (ρ1 0) = 0
    rw [hρ0, hσ0]
  · refine lt_of_le_of_ne (hσm (hρmaps hτmm) hτnn hρC) fun e => ?_
    change σ (ρ1 τm) = σ τn at e
    have h3 : pos K .bare h (y m) τm = pos K .bare h un τn := by
      rw [hρe τm le_rfl, (hσ (ρ1 τm) (hρmaps hτmm).2).1, e, heτ]
    have h4 : pos K .bare h (y m) τm ∈ pos K .bare h (y m) '' Icc 0 τm :=
      mem_image_of_mem _ hτmm
    have h5 : pos K .bare h (y m) τm ∈ pt '' closedBall 0 M := by
      revert h4
      rw [h3]
      generalize pos K .bare h un τn = X
      intro h4
      induction X using OnePoint.rec with
      | infty => exact absurd h4 hP
      | coe z =>
        refine mem_image_of_mem _ ?_
        rw [mem_closedBall, dist_zero_right]
        exact (hR z h4).trans (le_max_left _ _)
    rw [h3] at h5
    exact hfar_n h5
  · exact (hρe s hs).trans (hσ (ρ1 s) (hρmaps ⟨bot_le, hs⟩).2).1

/-! ### The turns on almost every field and every independent seed list -/

theorem ae_farTurns {K : ℝ} (hK4 : 4 < K) (hK8 : K < 8) (h35 : type_of% @IGBlueprint.Lib.N35_3.n35_3)
    {R : Type} [MeasurableSpace R] (μ : Measure R) [IsProbabilityMeasure μ] (Y : R → SeedList)
    (hY : Measurable Y) (hμ : ∀ᵐ e ∂μ, inHalf (Y e)) :
    ∀ᵐ p ∂μ.prod (Word.bare.field K),
      (∀ q, (radialTarget K .bare (Y p.1 q) p.2).life = ⊤ ∧
        (radialTarget K .bare (Y p.1 q) p.2).valid) → FarTurns K p.2 (Y p.1) := by
  have hK0 : 0 < K := by linarith
  have : IsProbabilityMeasure (Word.bare.field K) :=
    N7_3Base.isProbabilityMeasure_word_field hK0 _
  set ν := Word.bare.field K with hν
  have h1 := h35 K .bare hK4 (bare_branching K hK4) _ _ _ _ N7_4.stripChart_exchange
  have hagree := h1.2.2.2
  have hGI {u : ℂ} (hu : u ∈ QuantumZipper.H) : interiorGraph K .bare u :=
    N35_3.interiorGraph_of_branching hK4 (bare_branching K hK4) hu
  have hpair : ∀ u v : ℂ, u ∈ QuantumZipper.H → v ∈ QuantumZipper.H → u ≠ v →
      ∀ᵐ h ∂ν, PairAgree K .bare 1 h u v := by
    intro u v hu hv huv
    set z : SeedList := fun n => if n = 0 then u else v with hz
    have hzm (n : ℕ) : z n ∈ QuantumZipper.H := by
      simp only [hz]
      split_ifs
      exacts [hu, hv]
    filter_upwards [bare_pair_agree hK4 z hzm (fun n => hGI (hzm n)) hagree] with h hh
    exact hh 0 1 huv
  -- the fixed probes
  have hgood : ∀ᵐ h ∂ν, ∀ i, GoodBranch (Word.bare.circular K (dp i)) (bj K (dp i))
      (radialTarget K .bare (dp i) h) := ae_all_iff.2 fun i => ae_good_bare hK4 (dp_mem i)
  have hdd : ∀ᵐ h ∂ν, ∀ i j, PairAgree K .bare 1 h (dp i) (dp j) := by
    obtain ⟨en, hen⟩ := exists_surjective_nat (ℚ × ℚ)
    set z : SeedList := fun n => dp (en n) with hz
    filter_upwards [bare_pair_agree hK4 z (fun n => dp_mem _) (fun n => hGI (dp_mem _)) hagree]
      with h hh i j
    by_cases hij : dp i = dp j
    · rw [hij]
      exact pairAgree_self K .bare 1 h _
    obtain ⟨a, rfl⟩ := hen i
    obtain ⟨b, rfl⟩ := hen j
    exact hh a b hij
  obtain ⟨m0, hfar0⟩ := ae_far hK4 hK8 h35 (α := 0) (Or.inl rfl)
  obtain ⟨m1, hfar1⟩ := ae_far hK4 hK8 h35 (α := fullTurn) (Or.inr rfl)
  -- the seeds against the fixed probes
  have hI : Complex.I ∈ QuantumZipper.H := show (0 : ℝ) < Complex.I.im by simp
  set c : ℕ → R → QuantumZipper.H := fun q e =>
    ⟨if Y e q ∈ QuantumZipper.H then Y e q else Complex.I, by split_ifs with h; exacts [h, hI]⟩
    with hc
  have hcm (q : ℕ) : Measurable (c q) := by
    refine Measurable.subtype_mk (Measurable.ite ?_ ((measurable_pi_apply q).comp hY)
      measurable_const)
    exact ((measurable_pi_apply q).comp hY) isOpenH.measurableSet
  set d : ℚ × ℚ → R → QuantumZipper.H := fun i _ => ⟨dp i, dp_mem i⟩ with hd
  have hyd : ∀ᵐ p ∂μ.prod ν, ∀ (q : ℕ) (i : ℚ × ℚ),
      (radialTarget K .bare (c q p.1).1 p.2).life = ⊤ →
      (radialTarget K .bare (c q p.1).1 p.2).valid →
      (radialTarget K .bare (dp i) p.2).life = ⊤ →
      (radialTarget K .bare (dp i) p.2).valid →
      PairAgree K .bare 1 p.2 (c q p.1).1 (dp i) :=
    ae_all_iff.2 fun q => ae_all_iff.2 fun i =>
      ae_random_pair hK4 hpair μ (c q) (d i) (hcm q) measurable_const
  have hdy : ∀ᵐ p ∂μ.prod ν, ∀ (i : ℚ × ℚ) (q : ℕ),
      (radialTarget K .bare (dp i) p.2).life = ⊤ →
      (radialTarget K .bare (dp i) p.2).valid →
      (radialTarget K .bare (c q p.1).1 p.2).life = ⊤ →
      (radialTarget K .bare (c q p.1).1 p.2).valid →
      PairAgree K .bare 1 p.2 (dp i) (c q p.1).1 :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun q =>
      ae_random_pair hK4 hpair μ (d i) (c q) measurable_const (hcm q)
  have hsnd : Measure.QuasiMeasurePreserving Prod.snd (μ.prod ν) ν :=
    Measure.quasiMeasurePreserving_snd
  have hfst : Measure.QuasiMeasurePreserving Prod.fst (μ.prod ν) μ :=
    Measure.quasiMeasurePreserving_fst
  filter_upwards [hfst.ae hμ, hsnd.ae hgood, hsnd.ae hdd, hsnd.ae hfar0, hsnd.ae hfar1, hyd, hdy]
    with p hy hg hdd' h0 h1' hyd' hdy' hreg
  have hcq (q : ℕ) : (c q p.1).1 = Y p.1 q := if_pos (hy.1.1 (mem_range_self q))
  have hdg (i : ℚ × ℚ) : (radialTarget K .bare (dp i) p.2).life = ⊤ ∧
      (radialTarget K .bare (dp i) p.2).valid := ⟨(hg i).life, (hg i).valid⟩
  refine farTurns_of_good ⟨hy, hreg, hg, hdd', fun q i => ?_, fun i q => ?_⟩ fun α hα => ?_
  · have := hyd' q i
    rw [hcq q] at this
    exact this (hreg q).1 (hreg q).2 (hdg i).1 (hdg i).2
  · have := hdy' i q
    rw [hcq q] at this
    exact this (hdg i).1 (hdg i).2 (hreg q).1 (hreg q).2
  · rcases hα with e | e
    · exact ⟨m0, e ▸ h0⟩
    · exact ⟨m1, e ▸ h1'⟩

end IGBlueprint.Lib.N36_3
