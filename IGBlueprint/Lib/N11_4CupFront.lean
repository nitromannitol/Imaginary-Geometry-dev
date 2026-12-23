import IGBlueprint.Lib.N11_4CupMass
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N15_1Screen
import IGBlueprint.Lib.N43_3FinLnc

/-!
# Node 11.4: the departure front of the example has positive mass

With all boundary weights zero the true stage of the example is the chord from `0` to `∞`. A chord
which follows a thin tube up the imaginary axis has a front at the box. The tube theorem
(node 11.2, taken as a hypothesis) gives these chords positive mass, and inner regularity gives a
compact set of crossings which keeps positive mass.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4

variable {η : ℝ}

/-- **What an upward chord does until it first meets `w`.** -/
theorem up_front (he : Eta η) {c : Curve} (hs : c.Simple) {G : ℝ → ℂ} {A : ℝ}
    (hA : A ∈ Ioo (0:ℝ) 1) (hrun : ∀ t ∈ Icc (0:ℝ) A, c.run t = pt (G t))
    (hGc : ContinuousOn G (Icc 0 A)) (h0 : G 0 = 0) (htop : 1 - 2 * η < (G A).im)
    (hre : ∀ t ∈ Icc (0:ℝ) A, |(G t).re| ≤ η / 8)
    (hup : ∀ s ∈ Icc (0:ℝ) A, ∀ t ∈ Icc (0:ℝ) A, s ≤ t → (G s).im ≤ (G t).im + η / 4)
    (hpos : ∀ t ∈ Icc (0:ℝ) A, 0 ≤ (G t).im) :
    let B := (cupData η ∅).box
    let u := c.through B.w
    u = u.through B.w ∧ u.finish ∈ B.w ∧ B.crossing u ∈ crossSet η ∧
      (cupData η ∅).outer.follows (B.toV u).rev ∧ B.exterior (B.toV u) := by
  intro B u
  have h1 := he.pos
  have h2 := he.le
  set v := (cupData η ∅).box.v with hv
  set w := (cupData η ∅).box.w with hw
  have hBv : B.v = v := rfl
  have hBw : B.w = w := rfl
  set y : ℝ → ℝ := fun s => (G s).im with hy
  have hyc : ContinuousOn y (Icc 0 A) := Complex.continuous_im.comp_continuousOn hGc
  have hy0 : y 0 = 0 := by simp [hy, h0]
  have hAI : Icc (0:ℝ) A ⊆ unitInterval := Icc_subset_Icc le_rfl hA.2.le
  have hsidev : ∀ s ∈ Icc (0:ℝ) A, (c.run s ∈ v ↔ y s = 1 - 4 * η) := by
    intro s hs
    rw [hrun s hs]
    constructor
    · intro hm
      have := line_im ∅ hm
      simp only [hy]
      rw [this]
      ring
    · intro hm
      refine line_mem he ∅ (x := 0) ⟨le_rfl, zero_le_two⟩ (by linarith [hre s hs]) ?_
      change y s = _
      rw [hm]
      ring
  have hsidew : ∀ s ∈ Icc (0:ℝ) A, (c.run s ∈ w ↔ y s = 1 - 2 * η) := by
    intro s hs
    rw [hrun s hs]
    constructor
    · intro hm
      have := line_im ∅ hm
      simp only [hy]
      rw [this]
      ring
    · intro hm
      refine line_mem he ∅ (x := 2) ⟨zero_le_two, le_rfl⟩ (by linarith [hre s hs]) ?_
      change y s = _
      rw [hm]
      ring
  -- the first time on `w`
  set T1 := Icc (0:ℝ) A ∩ y ⁻¹' {1 - 2 * η} with hT1
  have hT1c : IsCompact T1 :=
    isCompact_Icc.of_isClosed_subset (hyc.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  have hIVT : ∀ a b : ℝ, a ∈ Icc (0:ℝ) A → b ∈ Icc (0:ℝ) A → a ≤ b → ∀ z : ℝ,
      y a ≤ z → z ≤ y b → ∃ s ∈ Icc a b, y s = z := by
    intro a b ha hb hab z haz hzb
    exact intermediate_value_Icc hab (hyc.mono (Icc_subset_Icc ha.1 hb.2)) ⟨haz, hzb⟩
  have h0A : (0:ℝ) ∈ Icc (0:ℝ) A := ⟨le_rfl, hA.1.le⟩
  have hT1n : T1.Nonempty := by
    obtain ⟨s, hs, e⟩ := hIVT 0 A h0A ⟨hA.1.le, le_rfl⟩ hA.1.le (1 - 2 * η)
      (by rw [hy0]; linarith) htop.le
    exact ⟨s, hs, e⟩
  set τ := sInf T1 with hτ
  obtain ⟨hτI, hyτ⟩ : τ ∈ T1 := hT1c.sInf_mem hT1n
  change y τ = 1 - 2 * η at hyτ
  have hτU : τ ∈ unitInterval := hAI hτI
  have hτmin : ∀ s ∈ Icc (0:ℝ) A, y s = 1 - 2 * η → τ ≤ s := fun s hs e =>
    csInf_le hT1c.bddBelow ⟨hs, e⟩
  have hτsub : Icc (0:ℝ) τ ⊆ Icc (0:ℝ) A := Icc_subset_Icc le_rfl hτI.2
  have hbelow : ∀ s ∈ Icc (0:ℝ) τ, y s ≤ 1 - 2 * η := by
    intro s hs
    by_contra hc
    obtain ⟨s', hs', e⟩ := hIVT 0 s h0A (hτsub hs) hs.1 (1 - 2 * η)
      (by rw [hy0]; linarith) (le_of_lt (not_le.1 hc))
    have h3 := hτmin s' (hτsub ⟨hs'.1, hs'.2.trans hs.2⟩) e
    have h4 : s' = s := le_antisymm hs'.2 (hs.2.trans h3)
    rw [h4] at e
    exact hc e.le
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτI.1 fun e => ?_
    rw [← e, hy0] at hyτ
    linarith
  have hfirst : c.firstTime w = τ := by
    refine le_antisymm (N15_3G1Cut.firstTime_le hτU ((hsidew τ hτI).2 hyτ)) ?_
    refine le_csInf (insert_nonempty _ _) ?_
    rintro s (rfl | ⟨hs, hm⟩)
    · exact hτU.2
    · rcases le_or_gt s A with h | h
      · exact hτmin s ⟨hs.1, h⟩ ((hsidew s ⟨hs.1, h⟩).1 hm)
      · exact hτI.2.trans h.le
  -- the front
  have hu_eq : u = c.part 0 τ := by
    show c.part 0 (c.firstTime w) = c.part 0 τ
    rw [hfirst]
  obtain ⟨φ, hφ, hui, hurun⟩ := part_run hs unitInterval.zero_mem hτU hτ0.ne
  rw [← hu_eq] at hui hurun
  simp only [zero_add, sub_zero] at hurun
  have hτφ : ∀ s ∈ unitInterval, τ * φ s ∈ Icc (0:ℝ) τ := fun s hs =>
    ⟨mul_nonneg hτI.1 (hφ.maps hs).1, mul_le_of_le_one_right hτI.1 (hφ.maps hs).2⟩
  have hufirst : u.firstTime w = 1 := by
    refine le_antisymm (N2_9.firstTime_le_one _ _) ?_
    refine le_csInf (insert_nonempty _ _) ?_
    rintro s (rfl | ⟨hs, hm⟩)
    · exact le_rfl
    rw [hurun s hs] at hm
    have hm' := hτmin _ (hτsub (hτφ s hs)) ((hsidew _ (hτsub (hτφ s hs))).1 hm)
    have h3 : 1 ≤ φ s := by
      by_contra hc
      have := mul_lt_mul_of_pos_left (not_le.1 hc) hτ0
      linarith
    have h4 : φ s = φ 1 := by rw [hφ.one]; exact le_antisymm (hφ.maps hs).2 h3
    exact (hφ.mono.injOn hs unitInterval.one_mem h4).ge
  have huu : u = u.through w := by
    show u = u.part 0 (u.firstTime w)
    rw [hufirst, StrongMarkov.part_zero_one']
  have hufin : u.finish ∈ w := by
    show u.run 1 ∈ w
    rw [hurun 1 unitInterval.one_mem, hφ.one, mul_one]
    exact (hsidew τ hτI).2 hyτ
  -- the reversal
  obtain ⟨φ', hφ', hri, hrrun⟩ := part_run hui unitInterval.one_mem unitInterval.zero_mem
    one_ne_zero
  change InjOn u.rev.run unitInterval at hri
  change ∀ x ∈ unitInterval, u.rev.run x = u.run (1 + (0 - 1) * φ' x) at hrrun
  set g : ℝ → ℝ := fun x => τ * φ (1 - φ' x) with hg
  have h1m : ∀ x ∈ unitInterval, 1 - φ' x ∈ unitInterval := fun x hx =>
    ⟨by linarith [(hφ'.maps hx).2], by linarith [(hφ'.maps hx).1]⟩
  have hgrun : ∀ x ∈ unitInterval, u.rev.run x = c.run (g x) := by
    intro x hx
    have e1 : 1 + (0 - 1) * φ' x = 1 - φ' x := by ring
    rw [hrrun x hx, e1, hurun _ (h1m x hx)]
  have hgI : ∀ x ∈ unitInterval, g x ∈ Icc (0:ℝ) τ := fun x hx => hτφ _ (h1m x hx)
  have hganti : StrictAntiOn g unitInterval := by
    intro a ha b hb hab
    refine mul_lt_mul_of_pos_left (hφ.mono (h1m b hb) (h1m a ha) ?_) hτ0
    have := hφ'.mono ha hb hab
    linarith
  have hgc : ContinuousOn g unitInterval := by
    refine continuousOn_const.mul (hφ.cont.comp (continuousOn_const.sub hφ'.cont) fun x hx => ?_)
    exact h1m x hx
  have hg0 : g 0 = τ := by simp only [hg, hφ'.zero, sub_zero, hφ.one, mul_one]
  have hg1 : g 1 = 0 := by simp only [hg, hφ'.one, sub_self, hφ.zero, mul_zero]
  -- the first time on `v` going back
  set T2 := unitInterval ∩ (fun x => y (g x)) ⁻¹' {1 - 4 * η} with hT2
  have hygc : ContinuousOn (fun x => y (g x)) unitInterval :=
    hyc.comp hgc fun x hx => hτsub (hgI x hx)
  have hT2c : IsCompact T2 :=
    isCompact_Icc.of_isClosed_subset (hygc.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  have hIVT' : ∀ b ∈ unitInterval, y (g b) ≤ 1 - 4 * η →
      ∃ x ∈ Icc 0 b, y (g x) = 1 - 4 * η := by
    intro b hb hyb
    have hsub : Icc (0:ℝ) b ⊆ unitInterval := Icc_subset_Icc le_rfl hb.2
    exact intermediate_value_Icc' hb.1 (hygc.mono hsub)
      ⟨hyb, by show _ ≤ y (g 0); rw [hg0, hyτ]; linarith⟩
  have hT2n : T2.Nonempty := by
    obtain ⟨x, hx, e⟩ := hIVT' 1 unitInterval.one_mem (by rw [hg1, hy0]; linarith)
    exact ⟨x, hx, e⟩
  set σ := sInf T2 with hσ
  obtain ⟨hσU, hyσ⟩ : σ ∈ T2 := hT2c.sInf_mem hT2n
  change y (g σ) = 1 - 4 * η at hyσ
  have hσmin : ∀ x ∈ unitInterval, y (g x) = 1 - 4 * η → σ ≤ x := fun x hx e =>
    csInf_le hT2c.bddBelow ⟨hx, e⟩
  have habove : ∀ x ∈ unitInterval, x ≤ σ → 1 - 4 * η ≤ y (g x) := by
    intro x hx hxσ
    by_contra hc
    obtain ⟨x', hx', e⟩ := hIVT' x hx (le_of_lt (not_le.1 hc))
    have h3 := hσmin x' ⟨hx'.1, hx'.2.trans hx.2⟩ e
    have h4 : x' = x := le_antisymm hx'.2 (hxσ.trans h3)
    rw [h4] at e
    exact hc e.ge
  have hσ0 : 0 < σ := by
    refine lt_of_le_of_ne hσU.1 fun e => ?_
    rw [← e, hg0, hyτ] at hyσ
    linarith
  have hrfirst : u.rev.firstTime v = σ := by
    refine le_antisymm (N15_3G1Cut.firstTime_le hσU ?_) ?_
    · rw [hgrun σ hσU]
      exact (hsidev _ (hτsub (hgI σ hσU))).2 hyσ
    refine le_csInf (insert_nonempty _ _) ?_
    rintro s (rfl | ⟨hs, hm⟩)
    · exact hσU.2
    rw [hgrun s hs] at hm
    exact hσmin s hs ((hsidev _ (hτsub (hgI s hs))).1 hm)
  set r := u.rev.through v with hr
  have hr_eq : r = u.rev.part 0 σ := by
    show u.rev.part 0 (u.rev.firstTime v) = u.rev.part 0 σ
    rw [hrfirst]
  obtain ⟨ψ, hψ, hrinj, hrr⟩ := part_run hri unitInterval.zero_mem hσU hσ0.ne
  rw [← hr_eq] at hrinj hrr
  simp only [zero_add, sub_zero] at hrr
  -- the crossing
  have hcr : B.crossing u = r.rev := by
    show ((u.through w).rev.through v).rev = r.rev
    rw [← huu]
  obtain ⟨ψ', hψ', hci, hcrun⟩ := part_run hrinj unitInterval.one_mem unitInterval.zero_mem
    one_ne_zero
  change InjOn r.rev.run unitInterval at hci
  change ∀ x ∈ unitInterval, r.rev.run x = r.run (1 + (0 - 1) * ψ' x) at hcrun
  set m : ℝ → ℝ := fun x => σ * ψ (1 - ψ' x) with hm
  have h1m' : ∀ x ∈ unitInterval, 1 - ψ' x ∈ unitInterval := fun x hx =>
    ⟨by linarith [(hψ'.maps hx).2], by linarith [(hψ'.maps hx).1]⟩
  have hmI : ∀ x ∈ unitInterval, m x ∈ unitInterval := fun x hx =>
    ⟨mul_nonneg hσU.1 (hψ.maps (h1m' x hx)).1,
      mul_le_one₀ hσU.2 (hψ.maps (h1m' x hx)).1 (hψ.maps (h1m' x hx)).2⟩
  have hmσ : ∀ x ∈ unitInterval, m x ≤ σ := fun x hx =>
    mul_le_of_le_one_right hσU.1 (hψ.maps (h1m' x hx)).2
  have hmrun : ∀ x ∈ unitInterval, r.rev.run x = c.run (g (m x)) := by
    intro x hx
    have e1 : 1 + (0 - 1) * ψ' x = 1 - ψ' x := by ring
    rw [hcrun x hx, e1, hrr _ (h1m' x hx), hgrun _ (hmI x hx)]
  have hm0 : m 0 = σ := by simp only [hm, hψ'.zero, sub_zero, hψ.one, mul_one]
  have hm1 : m 1 = 0 := by simp only [hm, hψ'.one, sub_self, hψ.zero, mul_zero]
  have hcross : r.rev ∈ crossSet η := by
    refine ⟨⟨⟨⟨hci, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · show r.rev.run 0 ∈ v
      rw [hmrun 0 unitInterval.zero_mem, hm0]
      exact (hsidev _ (hτsub (hgI σ hσU))).2 hyσ
    · show r.rev.run 1 ∈ w
      rw [hmrun 1 unitInterval.one_mem, hm1, hg0]
      exact (hsidew τ hτI).2 hyτ
    · rintro _ ⟨x, hx, rfl⟩
      have hgm := hgI _ (hmI x hx)
      rw [hmrun x hx, hrun _ (hτsub hgm)]
      refine ⟨_, ⟨?_, habove _ (hmI x hx) (hmσ x hx), hbelow _ hgm⟩, rfl⟩
      linarith [hre _ (hτsub hgm)]
    · refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ hmem
      have hx' := Ioo_subset_Icc_self hx
      have hψx := hψ'.maps' hx
      have h1x : 1 - ψ' x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hψx.2], by linarith [hψx.1]⟩
      have hψψ := hψ.maps' h1x
      have hm_pos : 0 < m x := mul_pos hσ0 hψψ.1
      have hm_lt : m x < σ := mul_lt_of_lt_one_right hσ0 hψψ.2
      have hgm := hgI _ (hmI x hx')
      have hgτ : g (m x) < τ := by
        have := hganti unitInterval.zero_mem (hmI x hx') hm_pos
        rwa [hg0] at this
      rw [hmrun x hx'] at hmem
      rcases hmem with hmem | hmem
      · have h3 := hσmin _ (hmI x hx') ((hsidev _ (hτsub hgm)).1 hmem)
        linarith
      · have h3 := hτmin _ (hτsub hgm) ((hsidew _ (hτsub hgm)).1 hmem)
        linarith
  -- the part before the crossing
  have htoV : B.toV u = (u.rev.after r).rev := by
    show ((u.through w).rev.after (B.crossing u).rev).rev = _
    rw [← huu, hcr, rev_rev']
  have hafter : u.rev.after r = u.rev.part σ 1 := by
    rw [hr_eq]
    exact after_of_simple hri hσU
  have hsub : (u.rev.after r).trace ⊆ pt '' {q : ℂ | |q.re| ≤ η / 8 ∧ q.im ∈ Icc 0 (1 - 15 / 4 * η)} := by
    rw [hafter, N15_1.trace_part _ hσU.1 hσU.2 le_rfl]
    rintro _ ⟨x, hx, rfl⟩
    have hxU : x ∈ unitInterval := ⟨hσU.1.trans hx.1, hx.2⟩
    have hgx := hgI x hxU
    rw [hgrun x hxU, hrun _ (hτsub hgx)]
    refine ⟨_, ⟨hre _ (hτsub hgx), hpos _ (hτsub hgx), ?_⟩, rfl⟩
    have hle : g x ≤ g σ := hganti.antitoneOn hσU hxU hx.1
    have h3 := hup _ (hτsub hgx) _ (hτsub (hgI σ hσU)) hle
    change y (g x) ≤ y (g σ) + η / 4 at h3
    change y (g x) ≤ 1 - 15 / 4 * η
    linarith
  refine ⟨huu, hufin, hcr ▸ hcross, ?_, ?_⟩
  · rw [htoV, rev_rev']
    have hn : (cupData η ∅).outer.n = 1 := rfl
    refine ⟨fun i => (i:ℝ), ⟨by simp, by simp [hn], fun i _ => by simp⟩, fun i hi => ?_⟩
    rw [hn, Nat.lt_one_iff] at hi
    subst hi
    simp only [Nat.cast_zero, Nat.zero_add, Nat.cast_one, StrongMarkov.part_zero_one']
    refine hsub.trans (image_mono fun q hq => ?_)
    show ‖q‖ < 1 - 18 / 5 * η
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    rw [abs_of_nonneg hq.2.1]
    linarith [hq.1, hq.2.2]
  · rw [htoV]
    refine ⟨?_, ?_⟩
    · rw [finish_rev_curve, hafter]
      have e : (u.rev.part σ 1).start = c.run (g σ) := by
        rw [N1_1J.part_start, hgrun σ hσU]
      rw [e]
      exact (hsidev _ (hτsub (hgI σ hσU))).2 hyσ
    · rw [trace_rev']
      refine disjoint_left.2 fun p hp hF => ?_
      obtain ⟨q, ⟨-, hq⟩, e⟩ := hsub hp
      obtain ⟨z, ⟨-, hz, -⟩, e'⟩ := hF
      have e2 : boxF η z = q := pt_inj (e'.trans e.symm)
      have h3 := congrArg Complex.im e2
      rw [boxF_im] at h3
      have h4 : η * (1 / 2 - 4) ≤ η * (z.re - 4) := mul_le_mul_of_nonneg_left (by linarith) h1.le
      linarith [hq.2]

/-- A compact set inside an open set keeps a spherical distance from the complement. -/
theorem sBall_room {K P : Set Sph} (hK : IsCompact K) (hP : IsOpen P) (hKP : K ⊆ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, sBall z δ ⊆ P := by
  have hc : IsCompact (K ×ˢ Pᶜ) := hK.prod hP.isClosed_compl.isCompact
  rcases (K ×ˢ Pᶜ).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun z hz p _ => by_contra fun hp => ?_⟩
    have : (z, p) ∈ K ×ˢ Pᶜ := ⟨hz, hp⟩
    rw [h] at this
    exact this
  obtain ⟨q, hq, hmin⟩ := hc.exists_isMinOn h CurveRepMeasurable.continuous_sdist.continuousOn
  have hne : q.1 ≠ q.2 := fun e => hq.2 (e ▸ hKP hq.1)
  exact ⟨_, N15_1.sdist_pos hne, fun z hz p hp => by_contra fun hpP =>
    absurd (show sdist z p < sdist q.1 q.2 from hp) (not_lt.2 (hmin (show (z, p) ∈ K ×ˢ Pᶜ from ⟨hz, hpP⟩)))⟩

/-- The true stage of the example with all weights zero. -/
abbrev flatStage : ChordData := trueStage fun _ => 0

theorem flat_cum (s : Side) (x : ℝ) : flatStage.w.cum s x = 0 := by
  rw [cum_eq]
  cases s <;> simp [flatStage, trueStage, Word.atSide, Side.select]

theorem flat_good (he : Eta η) : flatStage.good ∧ flatStage.bounded 2 1 := by
  have hd : Delta (min (η / 16 / π) κback) η :=
    ⟨lt_min (div_pos (div_pos he.pos (by norm_num)) Real.pi_pos) κback_pos, min_le_left _ _,
      min_le_right _ _⟩
  have h := ((validW_A (η := η) (B := 1) (N := 2) (r := fun _ => 0) he hd (fun _ => by norm_num)
    le_rfl (fun _ => by norm_num)).2.2.2.1 false)
  exact ⟨h.1, h.2.1⟩

/-- **A thin tube of upward chords.** -/
theorem up_tube (h11 : TubeMass) (he : Eta η) {k : ℝ} (hk : ordinary k) :
    ∃ T : Tube, 0 < ((chordal k flatStage.w)
        {c : Curve | c.finish = pole ∧ T.follows c}) ∧
      ∀ c : Curve, N4_5I.Good c → T.follows c →
        let B := (cupData η ∅).box
        let u := c.through B.w
        u = u.through B.w ∧ u.finish ∈ B.w ∧ B.crossing u ∈ crossSet η ∧
          (cupData η ∅).outer.follows (B.toV u).rev ∧ B.exterior (B.toV u) := by
  have h1 := he.pos
  have h2 := he.le
  set n : ℕ := ⌈16 / η⌉₊ with hn
  have h16 : (0:ℝ) < 16 / η := by positivity
  have hn0 : 0 < n := Nat.ceil_pos.2 h16
  have hnR : (0:ℝ) < n := Nat.cast_pos.2 hn0
  have hninv : 1 / (n:ℝ) ≤ η / 16 := by
    have h3 : 16 / η ≤ n := Nat.le_ceil _
    rw [div_le_iff₀ h1] at h3
    rw [div_le_iff₀ hnR]
    linarith
  set yy : ℕ → ℝ := fun i => (i:ℝ) / n with hyy
  set far : Set Sph := pt '' {q : ℂ | 1 - η / 8 < q.im} ∪ (pt '' closedBall (0:ℂ) 2)ᶜ with hfar
  set P : ℕ → Set Sph := fun i => if i < n then pt '' ball (I * (yy i : ℂ)) (η / 8) else far
    with hP
  set T : Tube := ⟨n + 1, P⟩ with hT
  have hopen : ∀ s : Set ℂ, IsOpen s → IsOpen (pt '' s) := fun s hs =>
    OnePoint.isOpenEmbedding_coe.isOpenMap _ hs
  have hPo : ∀ i, IsOpen (P i) := by
    intro i
    simp only [hP]
    split_ifs
    · exact hopen _ isOpen_ball
    · refine (hopen _ (isOpen_lt continuous_const Complex.continuous_im)).union ?_
      exact ((isCompact_closedBall (0:ℂ) 2).image
        OnePoint.isOpenEmbedding_coe.continuous).isClosed.isOpen_compl
  have hTv : T.valid := ⟨Nat.succ_pos n, fun i _ => hPo i⟩
  -- the trail up the imaginary axis
  have hI : (0:ℝ) < I.im := by simp
  set F0 : ℝ → Sph := fun t => Ez I ((2 * t - 1 : ℝ) : ℂ) with hF0
  have hx : ∀ t ∈ unitInterval, ‖((2 * t - 1 : ℝ) : ℂ)‖ ≤ 1 := by
    intro t ht
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have hF0c : ContinuousOn F0 unitInterval :=
    ((Ez_cont hI).comp (by fun_prop : Continuous fun t : ℝ => ((2 * t - 1 : ℝ) : ℂ))).continuousOn
  have hF0i : InjOn F0 unitInterval := by
    intro a _ b _ e
    have e1 := congrArg (mob I) e
    simp only [hF0, mob_Ez hI] at e1
    have := Complex.ofReal_injective e1
    linarith
  have hF00 : F0 0 = pt 0 := by
    have e : ((2 * (0:ℝ) - 1 : ℝ) : ℂ) = -1 := by push_cast; ring
    show Ez I _ = _
    rw [e, Ez_of_ne (by norm_num : (-1:ℂ) ≠ 1), Complex.conj_I]
    congr 1
    ring
  have hF01 : F0 1 = pole := by
    have e : ((2 * (1:ℝ) - 1 : ℝ) : ℂ) = 1 := by push_cast; ring
    show Ez I _ = _
    rw [e, Ez_one]
  have hF0ax : ∀ t : ℝ, t < 1 → F0 t = pt (I * ((t / (1 - t) : ℝ) : ℂ)) := by
    intro t ht
    have h3 : (1:ℝ) - t ≠ 0 := by linarith
    have h4 : ((2 * t - 1 : ℝ) : ℂ) ≠ 1 := fun e => by
      have : 2 * t - 1 = 1 := Complex.ofReal_injective (by rw [e, Complex.ofReal_one])
      linarith
    have h5 : (1:ℂ) - (t:ℂ) ≠ 0 := by exact_mod_cast h3
    have h6 : (1:ℂ) - ((2 * t - 1 : ℝ) : ℂ) ≠ 0 := sub_ne_zero.2 (Ne.symm h4)
    show Ez I _ = _
    rw [Ez_of_ne h4, Complex.conj_I]
    congr 1
    rw [div_eq_iff h6]
    push_cast
    field_simp
    ring
  set c'' := Curve.ofFun F0 with hc''
  obtain ⟨φ, hφ, hrun⟩ := N29_7Fin.run_ofFun hF0c hF0i
  have hcpart : ∀ u ∈ unitInterval, c''.run u ∈ closure half := by
    intro u hu
    rw [hrun u hu]
    exact Ez_mem hI.le (hx _ (hφ.maps hu))
  have hci : InjOn c''.run unitInterval := by
    intro a ha b hb e
    rw [hrun a ha, hrun b hb] at e
    exact hφ.mono.injOn ha hb (hF0i (hφ.maps ha) (hφ.maps hb) e)
  have hmid : Middle c'' := by
    refine ⟨⟨?_, ?_, ?_⟩, hci, ?_⟩
    · show c''.run 0 = pt 0
      rw [hrun 0 unitInterval.zero_mem, hφ.zero, hF00]
    · show c''.run 1 = pole
      rw [hrun 1 unitInterval.one_mem, hφ.one, hF01]
    · rintro _ ⟨u, hu, rfl⟩
      exact hcpart u hu
    · rintro _ ⟨u, hu, rfl⟩
      have hu' := Ioo_subset_Icc_self hu
      have h3 := hφ.maps' hu
      have h4 : ‖((2 * φ u - 1 : ℝ) : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [h3.1, h3.2]
      have h5 : ((2 * φ u - 1 : ℝ) : ℂ) ≠ 1 := fun e => by
        rw [e, norm_one] at h4
        exact lt_irrefl _ h4
      rw [hrun u hu']
      show Ez I _ ∈ half
      rw [Ez_of_ne h5]
      exact mem_half.2 (cayley_im_pos hI h4)
  -- the division of the trail
  set tt : ℕ → ℝ := fun i => if i ≤ n then (i:ℝ) / (n + i) else 1 with htt
  have htt_le : ∀ i, i ≤ n → tt i = (i:ℝ) / (n + i) := fun i hi => if_pos hi
  have htt_top : tt (n + 1) = 1 := if_neg (by omega)
  have httI : ∀ i, tt i ∈ unitInterval := by
    intro i
    simp only [htt]
    split_ifs
    · have h3 : (0:ℝ) < n + i := by positivity
      exact ⟨by positivity, (div_le_one h3).2 (le_add_of_nonneg_left hnR.le)⟩
    · exact unitInterval.one_mem
  have httm : ∀ i ≤ n, tt i < tt (i + 1) := by
    intro i hi
    rcases hi.lt_or_eq with h | h
    · rw [htt_le i hi, htt_le (i + 1) h]
      have h3 : (0:ℝ) < n + i := by positivity
      have h4 : (0:ℝ) < n + ((i + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_div_iff₀ h3 h4]
      push_cast
      nlinarith
    · rw [h, htt_top, htt_le n le_rfl, div_lt_one (by positivity)]
      linarith
  have hsurj : ∀ i, ∃ a ∈ unitInterval, φ a = tt i := by
    intro i
    exact intermediate_value_Icc zero_le_one hφ.cont
      (by rw [hφ.zero, hφ.one]; exact httI i)
  choose a haI haφ using hsurj
  have ha_lt : ∀ i ≤ n, a i < a (i + 1) := by
    intro i hi
    refine (hφ.mono.lt_iff_lt (haI i) (haI (i + 1))).1 ?_
    rw [haφ, haφ]
    exact httm i hi
  have ha0 : a 0 = 0 := by
    refine hφ.mono.injOn (haI 0) unitInterval.zero_mem ?_
    rw [haφ, hφ.zero, htt_le 0 (Nat.zero_le _)]
    simp
  have ha1 : a (n + 1) = 1 := by
    refine hφ.mono.injOn (haI _) unitInterval.one_mem ?_
    rw [haφ, hφ.one, htt_top]
  -- the pieces of the trail lie in the patches
  have hheight : ∀ (j : ℕ) (t : ℝ), t < 1 → (j:ℝ) / (n + j) ≤ t → yy j ≤ t / (1 - t) := by
    intro j t ht hjt
    have h3 : (0:ℝ) < n + j := by positivity
    rw [div_le_iff₀ h3] at hjt
    show (j:ℝ) / n ≤ t / (1 - t)
    rw [div_le_div_iff₀ hnR (by linarith)]
    nlinarith
  have hheight' : ∀ (j : ℕ) (t : ℝ), t < 1 → t ≤ (j:ℝ) / (n + j) → t / (1 - t) ≤ yy j := by
    intro j t ht hjt
    have h3 : (0:ℝ) < n + j := by positivity
    rw [le_div_iff₀ h3] at hjt
    show t / (1 - t) ≤ (j:ℝ) / n
    rw [div_le_div_iff₀ (by linarith) hnR]
    nlinarith
  have hK : ∀ i ≤ n, c''.run '' Icc (a i) (a (i + 1)) ⊆ P i := by
    rintro i hi _ ⟨u, hu, rfl⟩
    have huI : u ∈ unitInterval := ⟨(haI i).1.trans hu.1, hu.2.trans (haI (i + 1)).2⟩
    have hlo : tt i ≤ φ u := by
      rw [← haφ i]
      exact hφ.mono.monotoneOn (haI i) huI hu.1
    have hhi : φ u ≤ tt (i + 1) := by
      rw [← haφ (i + 1)]
      exact hφ.mono.monotoneOn huI (haI (i + 1)) hu.2
    rw [hrun u huI]
    rw [htt_le i hi] at hlo
    simp only [hP]
    split_ifs with h
    · have hi1 : i + 1 ≤ n := h
      rw [htt_le (i + 1) hi1] at hhi
      have ht1 : φ u < 1 := by
        refine hhi.trans_lt ?_
        have h3 : (0:ℝ) < n + ((i + 1 : ℕ) : ℝ) := by positivity
        rw [div_lt_one h3]
        linarith
      rw [hF0ax _ ht1]
      refine ⟨_, ?_, rfl⟩
      have l1 := hheight i _ ht1 hlo
      have l2 := hheight' (i + 1) _ ht1 hhi
      have l3 : yy (i + 1) = yy i + 1 / n := by
        simp only [hyy]
        push_cast
        ring
      rw [mem_ball, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_I, one_mul,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    · have hin : i = n := by omega
      rcases (hφ.maps huI).2.lt_or_eq with ht1 | ht1
      · left
        rw [hF0ax _ ht1]
        refine ⟨_, ?_, rfl⟩
        have l1 := hheight n _ ht1 (hin ▸ hlo)
        have l2 : yy n = 1 := div_self hnR.ne'
        show 1 - η / 8 < (I * ((φ u / (1 - φ u) : ℝ) : ℂ)).im
        rw [Complex.I_mul_im, Complex.ofReal_re]
        linarith
      · right
        rw [ht1, hF01]
        rintro ⟨q, -, e⟩
        exact OnePoint.coe_ne_infty q e
  -- the room
  have hroomi : ∀ i, ∃ δ : ℝ, 0 < δ ∧ (i ≤ n → ∀ z ∈ c''.run '' Icc (a i) (a (i + 1)),
      sBall z δ ⊆ P i) := by
    intro i
    by_cases hi : i ≤ n
    · have hc : IsCompact (c''.run '' Icc (a i) (a (i + 1))) :=
        isCompact_Icc.image (run_cont c'')
      obtain ⟨δ, hδ, h⟩ := sBall_room hc (hPo i) (hK i hi)
      exact ⟨δ, hδ, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hi⟩
  choose δs hδs hball using hroomi
  set δ : ℝ := (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one δs with hδ
  have hδ0 : 0 < δ := (Finset.lt_inf'_iff _).2 fun i _ => hδs i
  have hroom : T.room flatStage (fun _ => 0) δ := by
    refine ⟨1, one_pos, fun s x _ => ⟨fun _ => flat_cum s x, fun _ => flat_cum s x⟩, c'', a, hmid,
      ⟨ha0, ha1, fun i hi => (ha_lt i (Nat.lt_succ_iff.1 hi)).le⟩, fun i hi z hz p hp => ?_⟩
    have hin : i ≤ n := Nat.lt_succ_iff.1 hi
    rw [N15_1.trace_part c'' (haI i).1 (ha_lt i hin).le (haI (i + 1)).2] at hz
    have hdil : dilation 1 p = p := by
      induction p using OnePoint.rec with
      | infty => rfl
      | coe q =>
        show pt (((1:ℝ):ℂ) * q) = pt q
        rw [Complex.ofReal_one, one_mul]
    show id (dilation 1 p) ∈ P i
    rw [hdil]
    refine hball i hin z hz ?_
    exact lt_of_lt_of_le (show sdist z p < δ from hp.1)
      (Finset.inf'_le _ (Finset.mem_range.2 hi))
  obtain ⟨pm, hpm, hbound⟩ := h11 k δ 1 hk hδ0 one_pos (n + 1) (fun _ => 0)
    (fun _ => by norm_num)
  have hfg := flat_good he
  have hbd : flatStage.bounded (n + 1) 1 := fun s =>
    ⟨(hfg.2 s).1.trans (by omega), (hfg.2 s).2⟩
  have hmass := hbound flatStage T hfg.1 hbd hTv le_rfl hroom
  refine ⟨T, ?_, fun c hc hfol => ?_⟩
  · rw [pos_iff_ne_zero]
    intro h0
    have e : T.complete flatStage k = 0 := by
      have e1 : {c : Curve | c.finish = pole ∧ T.follows (c.map flatStage.f)} =
          {c : Curve | c.finish = pole ∧ T.follows c} := by
        ext c
        show (_ ∧ T.follows (c.map id)) ↔ _
        rw [N43_3Fin.map_id]
        rfl
      unfold Tube.complete inChart
      rw [e1, Measure.restrict_eq_zero.2 h0, Measure.map_zero]
    rw [e] at hmass
    simp only [measureReal_zero, Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero] at hmass
    linarith
  -- what a chord in the tube does
  obtain ⟨hs, h0, h1c, hcl, -⟩ := hc
  obtain ⟨b, ⟨hb0, hb1, hbm⟩, hbf⟩ := hfol
  have hTn : T.n = n + 1 := rfl
  have hbmono : ∀ i j, i ≤ j → j ≤ n + 1 → b i ≤ b j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun h => (ih (by omega)).trans (hbm j (hTn ▸ Nat.lt_succ_iff.2 (by omega)))
  have hbI : ∀ i ≤ n + 1, b i ∈ unitInterval := by
    intro i hi
    constructor
    · rw [← hb0]
      exact hbmono 0 i (Nat.zero_le _) hi
    · rw [← hb1]
      exact hTn ▸ hbmono i (n + 1) hi le_rfl
  have hpiece : ∀ i < n, ∀ s ∈ Icc (b i) (b (i + 1)),
      ∃ q ∈ ball (I * (yy i : ℂ)) (η / 8), c.run s = pt q := by
    intro i hi s hs'
    have h3 := hbf i (hTn ▸ (by omega : i < n + 1))
    have h4 := hbI i (by omega)
    have h5 := hbI (i + 1) (by omega)
    have h6 : (c.part (b i) (b (i + 1))).trace = c.run '' Icc (b i) (b (i + 1)) :=
      N15_1.trace_part c h4.1 (hbm i (hTn ▸ (by omega : i < n + 1))) h5.2
    change (c.part (b i) (b (i + 1))).trace ⊆ P i at h3
    rw [h6] at h3
    simp only [hP, if_pos hi] at h3
    obtain ⟨q, hq, e⟩ := h3 ⟨s, hs', rfl⟩
    exact ⟨q, hq, e.symm⟩
  have hfind : ∀ t ∈ Icc (0:ℝ) (b n), ∃ i < n, t ∈ Icc (b i) (b (i + 1)) := by
    intro t ht
    have : ∀ m ≤ n, 0 < m → t ≤ b m → ∃ i < m, t ∈ Icc (b i) (b (i + 1)) := by
      intro m
      induction m with
      | zero => intro _ h; exact absurd h (lt_irrefl 0)
      | succ m ih =>
        intro hm _ htm
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h
          exact ⟨0, Nat.zero_lt_one, by rw [hb0]; exact ht.1, htm⟩
        rcases le_or_gt (b m) t with h' | h'
        · exact ⟨m, Nat.lt_succ_self m, h', htm⟩
        obtain ⟨i, hi, h''⟩ := ih (by omega) h h'.le
        exact ⟨i, by omega, h''⟩
    exact this n le_rfl hn0 ht.2
  set A := b n with hAd
  have hAI : A ∈ unitInterval := hbI n (by omega)
  set G : ℝ → ℂ := fun t => (c.run t).elim 0 id with hG
  have hrunG : ∀ t ∈ Icc (0:ℝ) A, ∃ i < n, t ∈ Icc (b i) (b (i + 1)) ∧ c.run t = pt (G t) ∧
      G t ∈ ball (I * (yy i : ℂ)) (η / 8) := by
    intro t ht
    obtain ⟨i, hi, hti⟩ := hfind t ht
    obtain ⟨q, hq, e⟩ := hpiece i hi t hti
    have eq : G t = q := by simp only [hG, e]; rfl
    exact ⟨i, hi, hti, by rw [eq, e], eq ▸ hq⟩
  have hrun' : ∀ t ∈ Icc (0:ℝ) A, c.run t = pt (G t) := fun t ht => by
    obtain ⟨_, _, _, e, _⟩ := hrunG t ht
    exact e
  have hballim : ∀ (i : ℕ) (q : ℂ), q ∈ ball (I * (yy i : ℂ)) (η / 8) →
      |q.re| < η / 8 ∧ |q.im - yy i| < η / 8 := by
    intro i q hq
    rw [mem_ball, dist_eq_norm] at hq
    have h3 := (Complex.abs_re_le_norm (q - I * (yy i : ℂ))).trans_lt hq
    have h4 := (Complex.abs_im_le_norm (q - I * (yy i : ℂ))).trans_lt hq
    exact ⟨by simpa using h3, by simpa using h4⟩
  have hAlt1 : A < 1 := by
    refine lt_of_le_of_ne hAI.2 fun e => ?_
    have h3 := hrun' A ⟨hAI.1, le_rfl⟩
    rw [e, h1c] at h3
    exact OnePoint.coe_ne_infty _ h3.symm
  have htop : 1 - 2 * η < (G A).im := by
    obtain ⟨q, hq, e⟩ := hpiece (n - 1) (by omega) A
      ⟨hbmono _ _ (by omega) (by omega), by rw [show n - 1 + 1 = n from by omega]⟩
    have eq : G A = q := by simp only [hG, e]; rfl
    have h3 := (abs_lt.1 (hballim _ q hq).2).1
    have h4 : yy (n - 1) = 1 - 1 / n := by
      simp only [hyy]
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      field_simp
      simp
    rw [eq]
    linarith
  have hG0 : G 0 = 0 := by
    simp only [hG, h0]
    rfl
  have hA0 : 0 < A := by
    refine lt_of_le_of_ne hAI.1 fun e => ?_
    rw [← e, hG0, Complex.zero_im] at htop
    linarith
  have hGc : ContinuousOn G (Icc 0 A) := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 ?_
    change ContinuousOn (pt ∘ G) _
    refine (run_cont c).continuousOn.congr fun t ht => ?_
    exact (hrun' t ht).symm
  refine up_front he hs ⟨hA0, hAlt1⟩ hrun' hGc hG0 htop (fun t ht => ?_)
    (fun s hs' t ht hst => ?_) fun t ht => ?_
  · obtain ⟨i, _, _, _, hb⟩ := hrunG t ht
    exact (hballim i _ hb).1.le
  · obtain ⟨i, hi, hsi, _, hbs⟩ := hrunG s hs'
    obtain ⟨j, hj, htj, _, hbt⟩ := hrunG t ht
    rcases le_or_gt i j with h | h
    · have h3 := (abs_lt.1 (hballim i _ hbs).2).2
      have h4 := (abs_lt.1 (hballim j _ hbt).2).1
      have h5 : yy i ≤ yy j := div_le_div_of_nonneg_right (Nat.cast_le.2 h) hnR.le
      linarith
    · have h3 : b (j + 1) ≤ b i := hbmono _ _ h (by omega)
      have h4 : s = t := le_antisymm hst (htj.2.trans (h3.trans hsi.1))
      rw [h4]
      linarith
  · have h3 : c.run t ∈ closure half := hcl ⟨t, hAI |> fun h => ⟨ht.1, ht.2.trans h.2⟩, rfl⟩
    rw [hrun' t ht] at h3
    exact mem_closure_pt.1 h3

attribute [-instance] curveTopology in
/-- **The departure front has positive mass** for some compact set of crossings. -/
theorem front_pos (h11 : TubeMass) (he : Eta η) {k : ℝ} (hk : ordinary k) :
    ∃ K : Set Curve, compactCurves K ∧ (∀ c ∈ K, (cupData η K).box.across c) ∧
      0 < (flatStage.law k) (cupData η K).startEvent := by
  haveI := CurveMeas.sph_borel
  have hv : IsClosed (cupData η ∅).box.v := line_closed he ∅ 0
  have hw : IsClosed (cupData η ∅).box.w := line_closed he ∅ 2
  set μ := chordal k flatStage.w with hμ
  have hfg := (flat_good he).1
  have hleg : flatStage.w.legal :=
    ⟨hfg.1.1, fun s x _ => by rw [flat_cum]; norm_num⟩
  haveI : IsProbabilityMeasure μ := StageLaw.isProbabilityMeasure_chordal hk.1 hfg.1.1
  have hae := N4_5I.C3a k flatStage.w hk hfg.1 hleg
  obtain ⟨T, hpos, hthin⟩ := up_tube h11 he hk
  set S := {c : Curve | c.finish = pole ∧ T.follows c} with hS
  set S' := {c : Curve | c ∈ S ∧ N4_5I.Good c} with hS'
  have hSS' : 0 < μ S' := by
    refine hpos.trans_le (measure_mono_ae ?_)
    filter_upwards [hae] with c hc
    exact fun hcS => ⟨hcS, hc⟩
  set B := (cupData η ∅).box with hB
  set Φ : Curve → Curve := fun c => B.crossing (B.toW c) with hΦ
  have hrev : Measurable fun c : Curve => c.rev := N17_2Rev.continuous_rev.measurable
  have hΦm : Measurable Φ :=
    hrev.comp ((meas_thr hv).comp (hrev.comp ((meas_thr hw).comp (meas_thr hw))))
  have hmem : ∀ c ∈ S', Φ c ∈ crossSet η := fun c hc => (hthin c hc.2 hc.1.2).2.2.1
  set ν := (μ.restrict S').map Φ with hν
  have hνpos : 0 < ν (crossSet η) := by
    refine hSS'.trans_le ?_
    refine le_trans ?_ (Measure.le_map_apply hΦm.aemeasurable _)
    refine le_trans (le_of_eq (Measure.restrict_apply_self μ S').symm) (measure_mono ?_)
    exact hmem
  obtain ⟨K, hKsub, hKc, hKpos⟩ := (meas_crossSet he).exists_lt_isCompact_of_ne_top
    (μ := ν) (measure_ne_top ν _) hνpos
  have hcomp : compactCurves K := by
    refine ⟨hKc.measurableSet, fun g hg => ?_⟩
    obtain ⟨c, hc, u, hu, h⟩ := hKc.isSeqCompact hg
    exact ⟨c, hc, u, hu, (CurveMeas.directedLimit_iff _ _).2 h⟩
  refine ⟨K, hcomp, fun c hc => crossSet_across he K (hKsub hc), ?_⟩
  have h3 : 0 < μ (Φ ⁻¹' K ∩ S') := by
    have h4 : ν K = μ (Φ ⁻¹' K ∩ S') := by
      rw [hν, Measure.map_apply hΦm hKc.measurableSet,
        Measure.restrict_apply (hΦm hKc.measurableSet)]
    rw [← h4]
    exact hKpos
  have elaw : flatStage.law k = μ := by
    show μ.map (fun c => c.map id) = μ
    have e : (fun c : Curve => c.map id) = id := funext N43_3Fin.map_id
    rw [e, Measure.map_id]
  rw [elaw]
  refine h3.trans_le (measure_mono ?_)
  rintro c ⟨hcK, hcS⟩
  obtain ⟨m1, m2, -, m4, m5⟩ := hthin c hcS.2 hcS.1.2
  exact ⟨m1, m2, hcK, m4, m5⟩

attribute [-instance] curveTopology in
/-- **One compact set of crossings** for which both the crossing measure and the departure front
have positive mass. -/
theorem example_crossings (h11 : TubeMass) (he : Eta η) {k : ℝ} (hk : ordinary k) :
    ∃ K : Set Curve, compactCurves K ∧ (∀ c ∈ K, (cupData η K).box.across c) ∧
      0 < (cupData η K).base k univ ∧ 0 < (flatStage.law k) (cupData η K).startEvent := by
  obtain ⟨K1, c1, a1, p1⟩ := base_pos h11 he hk
  obtain ⟨K2, c2, a2, p2⟩ := front_pos h11 he hk
  have hc : compactCurves (K1 ∪ K2) := by
    refine ⟨c1.1.union c2.1, fun f hf => ?_⟩
    have key : ∀ K : Set Curve, compactCurves K → (∃ᶠ n in atTop, f n ∈ K) →
        ∃ c ∈ K, ∃ u : ℕ → ℕ, StrictMono u ∧ directedLimit atTop (f ∘ u) c := by
      intro K hK h
      obtain ⟨v, hv, hmem⟩ := extraction_of_frequently_atTop h
      obtain ⟨c, hcK, u, hu, hlim⟩ := hK.2 (f ∘ v) hmem
      exact ⟨c, hcK, v ∘ u, hv.comp hu, hlim⟩
    rcases frequently_or_distrib.1 (Frequently.of_forall (f := atTop) hf) with h | h
    · obtain ⟨c, hcK, h'⟩ := key K1 c1 h
      exact ⟨c, Or.inl hcK, h'⟩
    · obtain ⟨c, hcK, h'⟩ := key K2 c2 h
      exact ⟨c, Or.inr hcK, h'⟩
  refine ⟨K1 ∪ K2, hc, fun c h => h.elim (a1 c) (a2 c), ?_, ?_⟩
  · have e : ∀ K : Set Curve, (cupData η K).base k univ =
        (((cupData η ∅).fixed.law k).map fun c => c.through (cupData η ∅).box.v)
          {c | (cupData η K).rear c} := by
      intro K
      have hw : IsClosed (cupData η K).box.w := line_closed he K 2
      have hseg : Measurable (cupData η K).segment :=
        (meas_thr hw).comp N17_2Rev.continuous_rev.measurable
      show (((((cupData η ∅).fixed.law k).map fun c => c.through (cupData η ∅).box.v).restrict
        {c | (cupData η K).rear c}).map (cupData η K).segment) univ = _
      rw [Measure.map_apply hseg MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
    refine p1.trans_le ?_
    rw [e, e]
    refine measure_mono fun c hc => ?_
    exact ⟨hc.1, hc.2.1, Or.inl hc.2.2.1, hc.2.2.2⟩
  · refine p2.trans_le (measure_mono fun c hc => ?_)
    exact ⟨hc.1, hc.2.1, Or.inr hc.2.2.1, hc.2.2.2⟩

end IGBlueprint.Lib.N11_4
