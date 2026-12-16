import IGBlueprint.Lib.N1_1LiftTail

/-!
# Node 1.1, step 1C-b: from the lifted tail to `NullLiftFrom`

For a chord `c` of the half plane that reaches `∞` only at its end, and a cut time `0 < τ < 1`:
* the prefix `c.part 0 τ` is a finite prefix from `0` (`pre_part`), and its fill is the fill of
  `cf c` up to `r = τ/(1-τ)` (`Kx_part`);
* the tail after the prefix is `c.part τ 1` (`after_part`);
* a lift of the tail (`TailLift`) gives a null lift of `cf c` after `r` (`nullLift_of_tail`).

At `r = 0` the fill is empty and `cf c` is its own lift (`nullLift_zero`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.YuanCharacterisation IGBlueprint.Lib.CurveBorel
  IGBlueprint.Lib.CurveRepMeasurable IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-! ### Prefixes and suffixes -/

/-- The time `τ + (1 - τ) s`. -/
def sufI (τ s : I) : I :=
  ⟨(τ : ℝ) + (1 - τ) * s, by
    constructor <;> nlinarith [τ.2.1, τ.2.2, s.2.1, s.2.2]⟩

/-- The raw suffix `s ↦ p (τ + (1 - τ) s)`. -/
def sufRaw (p : RawCurve) (τ : I) : RawCurve :=
  ⟨fun s => p (sufI τ s),
    p.continuous.comp ((continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _)⟩

theorem part_suffix (c : Curve) (τ : I) : c.part τ 1 = Curve.ofRaw (sufRaw c.rep τ) := by
  unfold Curve.part
  refine N1_2.ofFun_eq_ofRaw fun u => ?_
  exact (N1_2.run_eq_rep c (sufI τ u)).symm

theorem part_run (c : Curve) {τ : ℝ} (hτ : τ ∈ I) {s : ℝ} (hs : s ∈ I) :
    (c.part 0 τ).run s = c.run (τ * s) := by
  rw [run_mk _ hs, rep_part c hτ]
  exact (N1_2.run_eq_rep c (scaleI ⟨τ, hτ⟩ ⟨s, hs⟩)).symm

/-- **The tail after a prefix.** -/
theorem after_part (c : Curve) {τ : ℝ} (hτ : τ ∈ I) (hL : 0 < Lc c) :
    c.after (c.part 0 τ) = c.part τ 1 := by
  have hex : ∃ e, ∃ t ∈ I, c.part 0 t = c.part 0 τ ∧ c.part t 1 = e := ⟨_, τ, hτ, rfl, rfl⟩
  obtain ⟨t, ht, h1, h2⟩ := Classical.epsilon_spec hex
  have htτ : t = τ := by
    have := congrArg Lc h1
    rw [Lc_part c ht, Lc_part c hτ] at this
    exact mul_right_cancel₀ hL.ne' this
  subst htτ
  exact h2.symm

theorem run_ne_pole_of {c : Curve} (hfirst : c.times pole = {1}) {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) :
    c.run v ≠ pole := fun h => by
  have : v ∈ c.times pole := ⟨⟨hv.1, hv.2.le⟩, h⟩
  rw [hfirst] at this
  exact absurd (mem_singleton_iff.1 this) hv.2.ne

theorem pt_value_run {c : Curve} (hfirst : c.times pole = {1}) {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) :
    pt (value (c.run v)) = c.run v := by
  obtain ⟨w, h⟩ := OnePoint.ne_infty_iff_exists.1 (run_ne_pole_of hfirst hv)
  rw [← h]
  rfl

/-- **A prefix of a chord is a finite prefix from `0`.** -/
theorem pre_part {c : Curve} (hc : IsChord half (pt 0) pole c) (hfirst : c.times pole = {1})
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) : Pre (c.part 0 τ) := by
  have hτ : τ ∈ I := ⟨hτ0, hτ1.le⟩
  have hmem : ∀ s ∈ I, τ * s ∈ Ico (0 : ℝ) 1 := fun s hs =>
    ⟨mul_nonneg hτ0 hs.1, lt_of_le_of_lt (mul_le_of_le_one_right hτ0 hs.2) hτ1⟩
  refine ⟨?_, ?_, fun s hs => ?_⟩
  · show (c.part 0 τ).run 0 = pt 0
    rw [part_run c hτ ⟨le_rfl, zero_le_one⟩, mul_zero]
    exact hc.1
  · rintro _ ⟨s, hs, rfl⟩
    rw [part_run c hτ hs]
    exact hc.2.2 ⟨τ * s, ⟨(hmem s hs).1, (hmem s hs).2.le⟩, rfl⟩
  · rw [part_run c hτ hs]
    exact run_ne_pole_of hfirst (hmem s hs)

theorem stretch_inv {t : ℝ} (ht : t < 1) : t / (1 - t) / (1 + t / (1 - t)) = t := by
  have h : 0 < 1 - t := by linarith
  field_simp
  ring

theorem stretch_le_iff {u τ : ℝ} (hu : 0 ≤ u) (hτ : τ < 1) :
    u / (1 + u) ≤ τ ↔ u ≤ τ / (1 - τ) := by
  rw [div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- **The fill of a prefix.** -/
theorem Kx_part {c : Curve} (hc : IsChord half (pt 0) pole c) (hfirst : c.times pole = {1})
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Kx (c.part 0 τ) = fillH (cf c '' Icc 0 (τ / (1 - τ))) := by
  have hτ : τ ∈ I := ⟨hτ0.le, hτ1.le⟩
  unfold Kx
  congr 1
  ext w
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hts : τ * s < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hτ0.le hs.2) hτ1
    have hts0 : 0 ≤ τ * s := mul_nonneg hτ0.le hs.1
    refine ⟨τ * s / (1 - τ * s), ⟨div_nonneg hts0 (by linarith), ?_⟩, ?_⟩
    · have h1 : τ * s / (1 - τ * s) / (1 + τ * s / (1 - τ * s)) ≤ τ := by
        rw [stretch_inv hts]
        exact mul_le_of_le_one_right hτ0.le hs.2
      exact (stretch_le_iff (div_nonneg hts0 (by linarith)) hτ1).1 h1
    · show value (c.run _) = value ((c.part 0 τ).run s)
      rw [stretch_inv hts, part_run c hτ hs]
  · rintro ⟨u, hu, rfl⟩
    have hle : u / (1 + u) ≤ τ := (stretch_le_iff hu.1 hτ1).2 hu.2
    have h0 : 0 ≤ u / (1 + u) := (stretch_mem hu.1).1
    refine ⟨u / (1 + u) / τ, ⟨div_nonneg h0 hτ0.le, (div_le_one hτ0).2 hle⟩, ?_⟩
    show value ((c.part 0 τ).run _) = value (c.run _)
    rw [part_run c hτ ⟨div_nonneg h0 hτ0.le, (div_le_one hτ0).2 hle⟩,
      mul_div_cancel₀ _ hτ0.ne']

/-! ### The null lift after a cut -/

/-- **A lifted tail gives a null lift of `cf c` after the cut.** -/
theorem nullLift_of_tail {c : Curve} (hc : IsChord half (pt 0) pole c)
    (hfirst : c.times pole = {1}) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hT : TailLift (c.part 0 τ) (c.part τ 1)) : NullLiftFrom (cf c) (τ / (1 - τ)) := by
  obtain ⟨ψ, hψc, hψH, hψrun, hψnull⟩ := hT
  set r := τ / (1 - τ) with hrdef
  have h1τ : 0 < 1 - τ := by linarith
  set τI : I := ⟨τ, hτ0.le, hτ1.le⟩
  set p' := sufRaw c.rep τI
  have hy : c.part τ 1 = Curve.ofRaw p' := part_suffix c τI
  have hsuf1 : sufI τI 1 = 1 := Subtype.ext (by show τ + (1 - τ) * 1 = 1; ring)
  have hp'1 : p' 1 = pole := by
    show c.rep (sufI τI 1) = pole
    rw [hsuf1, ← N1_2.run_eq_rep]
    exact hc.2.1
  have hp'ne : ∀ s : I, (s : ℝ) < 1 → p' s ≠ pole := fun s hs => by
    show c.rep (sufI τI s) ≠ pole
    rw [← N1_2.run_eq_rep]
    refine run_ne_pole_of hfirst ⟨(sufI τI s).2.1, ?_⟩
    show τ + (1 - τ) * s < 1
    nlinarith
  have hL' : 0 < Curve.clock p' 1 := by
    rcases (clock_nonneg p' 1).lt_or_eq with h | h
    · exact h
    · exfalso
      have := eq_of_clock_eq p' (show (0 : I) ≤ 1 from zero_le_one) (by rw [clock_zero, h])
      rw [hp'1] at this
      exact hp'ne 0 (by norm_num) this
  -- the time change
  let σ : ℝ → I := fun u => Set.projIcc 0 1 zero_le_one ((u / (1 + u) - τ) / (1 - τ))
  have hσ : ∀ u, r ≤ u → ((σ u : ℝ) = (u / (1 + u) - τ) / (1 - τ) ∧
      τ + (1 - τ) * (σ u : ℝ) = u / (1 + u) ∧ (σ u : ℝ) < 1) := fun u hu => by
    have hu0 : 0 ≤ u := le_trans (div_nonneg hτ0.le h1τ.le) hu
    have hs1 := stretch_mem hu0
    have hτs : τ ≤ u / (1 + u) := by
      by_contra hlt
      push_neg at hlt
      have := (stretch_le_iff hu0 hτ1).1 hlt.le
      have h2 : u / (1 + u) < τ := hlt
      have h3 : r < u ∨ r = u := hu.lt_or_eq
      rcases h3 with h3 | h3
      · linarith
      · rw [← h3, hrdef, stretch_inv hτ1] at h2
        exact lt_irrefl _ h2
    have hmem : (u / (1 + u) - τ) / (1 - τ) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) h1τ.le, (div_le_one h1τ).2 (by linarith [hs1.2])⟩
    have he : (σ u : ℝ) = (u / (1 + u) - τ) / (1 - τ) := by
      show ((Set.projIcc 0 1 zero_le_one _ : I) : ℝ) = _
      rw [Set.projIcc_of_mem _ hmem]
    refine ⟨he, ?_, ?_⟩
    · rw [he]
      field_simp
      ring
    · rw [he, div_lt_one h1τ]
      linarith [hs1.2]
  let v : ℝ → ℝ := fun u => (Phi p' (σ u) : ℝ)
  have hv1 : ∀ u, r ≤ u → v u < 1 := fun u hu => by
    by_contra hge
    push_neg at hge
    have hv : Phi p' (σ u) = 1 := Subtype.ext (le_antisymm (Phi p' (σ u)).2.2 hge)
    have h1 := rep_ofRaw_Phi hL' (σ u)
    have h2 := rep_ofRaw_Phi hL' 1
    rw [hv] at h1
    rw [Phi_one p' hL'] at h2
    rw [h1, hp'1] at h2
    exact hp'ne (σ u) (hσ u hu).2.2 h2
  have hvmem : ∀ u, r ≤ u → v u ∈ Ico (0 : ℝ) 1 := fun u hu => ⟨(Phi p' (σ u)).2.1, hv1 u hu⟩
  have hrun : ∀ u, r ≤ u → pt (invExt (Kx (c.part 0 τ)) (ψ (v u))) = c.run (u / (1 + u)) :=
    fun u hu => by
      rw [← hψrun (v u) (hvmem u hu), hy, N1_2.run_eq_rep _ (Phi p' (σ u)), rep_ofRaw_Phi hL']
      show c.rep (sufI τI (σ u)) = _
      rw [← N1_2.run_eq_rep]
      congr 1
      exact (hσ u hu).2.1
  have hvc : ContinuousOn v (Ici r) := by
    have h1 : ContinuousOn (fun u : ℝ => (u / (1 + u) - τ) / (1 - τ)) (Ici r) := by
      refine ((continuousOn_id.div (continuousOn_const.add continuousOn_id) fun u hu => ?_).sub
        continuousOn_const).div_const _
      have : (0 : ℝ) ≤ u := le_trans (div_nonneg hτ0.le h1τ.le) hu
      exact (show (0 : ℝ) < 1 + u by linarith).ne'
    exact continuous_subtype_val.comp_continuousOn
      ((Phi_continuous p').comp_continuousOn (continuous_projIcc.comp_continuousOn h1))
  have hK := Kx_part hc hfirst hτ0 hτ1
  rw [← hrdef] at hK
  unfold NullLiftFrom
  rw [← hK]
  refine ⟨fun u => ψ (v u), hψc.comp hvc fun u hu => hvmem u hu, fun u hu => hψH (hvmem u hu),
    fun u hu => ?_, ?_⟩
  · have := congrArg value (hrun u hu)
    exact this
  · refine measure_mono_null ?_ hψnull
    rintro t ⟨u, hu, hut⟩
    exact ⟨v u, hvmem u hu, hut⟩

/-- **The null lift at `0`.** -/
theorem nullLift_zero {c : Curve} (hc : IsChord half (pt 0) pole c) (hfirst : c.times pole = {1})
    (hn : volume c.realTrace = 0) : NullLiftFrom (cf c) 0 := by
  obtain ⟨hcc, h0, hH, -⟩ := cf_props hc hfirst
  obtain ⟨F, hF, -, hFeq⟩ := exists_isBdryExt_invExt le_rfl (hcc.mono Icc_subset_Ici_self)
    (hH.mono_left Icc_subset_Ici_self) h0
  have hA : fillH (cf c '' Icc 0 0) = ∅ := fillH_image_Icc_zero h0
  rw [hA] at hF hFeq
  have hg : EqOn (ConformalImage.mapOut ∅) id (QuantumZipper.H \ ∅) :=
    IsMapOut.eqOn isHPHull_empty (ConformalImage.isMapOut_mapOut isHPHull_empty) isMapOut_empty_id
  have hFH : EqOn F id QuantumZipper.H := fun w hw => by
    have hm := hF.mem w hw
    rw [hg hm.1] at hm
    exact hm.2
  have hcl : Hbar ⊆ closure QuantumZipper.H := by
    rw [show closure QuantumZipper.H = Hbar from Complex.closure_setOfPred_lt_im 0]
  have hFid : EqOn F id Hbar :=
    hFH.of_subset_closure hF.continuousOn continuousOn_id H_subset_Hbar hcl
  unfold NullLiftFrom
  rw [hA]
  refine ⟨cf c, hcc, hH, fun u hu => ?_, ?_⟩
  · rw [hFeq (hH hu), hFid (hH hu)]
    rfl
  · refine measure_mono_null ?_ hn
    rintro t ⟨u, hu, hut⟩
    have hv := stretch_mem (show (0 : ℝ) ≤ u from hu)
    show realPt t ∈ c.trace
    have : realPt t = c.run (u / (1 + u)) := by
      rw [← pt_value_run hfirst hv]
      show pt (t : ℂ) = _
      rw [← hut]
      rfl
    rw [this]
    exact ⟨_, ⟨hv.1, hv.2.le⟩, rfl⟩

end IGBlueprint.Lib.N1_1
