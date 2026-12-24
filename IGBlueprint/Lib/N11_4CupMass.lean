import IGBlueprint.Lib.N11_4CupShield
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N11_4CupDisc
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N29_7FinRun
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.StageLaw

/-!
# Node 11.4: the front of the example has positive mass

A chord which follows a thin tube along the segment from `i` to `0` gives a crossing of the box.
The tube theorem (node 11.2, taken as a hypothesis) gives these chords positive mass, and inner
regularity gives a compact set of crossings which keeps positive mass.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4

variable {η : ℝ} {K : Set Curve}

/-- The statement of node 11.2. -/
def TubeMass : Prop :=
  ∀ (k δ B : ℝ), ordinary k → 0 < δ → 0 < B → ∀ (N : ℕ) (r : Side → ℝ), (∀ s, -2 < r s) →
    ∃ p : ℝ, 0 < p ∧ ∀ (d : ChordData) (T : Tube), d.good → d.bounded N B → T.valid → T.n ≤ N →
      T.room d r δ → p ≤ (T.complete d k).real univ

/-! ## The sides of the box -/

theorem line_mem (he : Eta η) (K : Set Curve) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2) {q : ℂ}
    (hre : |q.re| ≤ η) (him : q.im = 1 + η * (x - 4)) : pt q ∈ (cupData η K).box.line x := by
  have h1 := he.pos
  have h3 : |-(q.re / η)| ≤ 1 := by
    rw [abs_neg, abs_div, abs_of_pos h1, div_le_one h1]
    exact hre
  set z : ℂ := ⟨x, -(q.re / η)⟩ with hz
  refine ⟨z, ⟨⟨⟨?_, ?_⟩, ?_⟩, rfl⟩, ?_⟩
  · show (-4:ℝ) ≤ x
    linarith [hx.1]
  · show x ≤ 5
    linarith [hx.2]
  · show |-(q.re / η)| ≤ 4
    linarith
  show pt (boxF η z) = pt q
  congr 1
  rw [boxF_eq]
  have e1 : -(η * z.im) = q.re := by
    show -(η * -(q.re / η)) = q.re
    field_simp
  have e2 : 1 + η * (z.re - 4) = q.im := by rw [him]
  rw [e1, e2]
  exact Complex.re_add_im q

theorem line_im {x : ℝ} (K : Set Curve) {q : ℂ} (h : pt q ∈ (cupData η K).box.line x) :
    q.im = 1 + η * (x - 4) := by
  obtain ⟨z, ⟨-, hz⟩, e⟩ := h
  have e' : boxF η z = q := pt_inj e
  rw [← e', boxF_im, hz]

theorem line_closed (he : Eta η) (K : Set Curve) (x : ℝ) :
    IsClosed ((cupData η K).box.line x) := by
  have hf : IsCompact EndBox.frame := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have e : EndBox.frame = (Complex.re ⁻¹' Icc (-4) 5) ∩ ((fun z : ℂ => |z.im|) ⁻¹' Iic 4) := rfl
      rw [e]
      exact (isClosed_Icc.preimage Complex.continuous_re).inter
        (isClosed_Iic.preimage Complex.continuous_im.abs)
    · refine (isBounded_closedBall (x := (0:ℂ)) (r := 9)).subset fun z hz => ?_
      rw [mem_closedBall_zero_iff]
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      have h3 : |z.re| ≤ 5 := abs_le.2 ⟨by linarith [hz.1.1], hz.1.2⟩
      linarith [hz.2]
  refine ((hf.inter_right (isClosed_eq Complex.continuous_re continuous_const)).image ?_).isClosed
  refine pt_cont.comp ?_
  unfold boxF
  fun_prop

/-! ## Curves given by an injective run -/

theorem run_cont (c : Curve) : Continuous c.run := N17_2Window.continuous_run c

theorem part_run {d : Curve} (hd : InjOn d.run unitInterval) {a b : ℝ} (ha : a ∈ unitInterval)
    (hb : b ∈ unitInterval) (hab : a ≠ b) :
    ∃ ψ, N29_7Fin.Clock ψ ∧ InjOn (d.part a b).run unitInterval ∧
      ∀ u ∈ unitInterval, (d.part a b).run u = d.run (a + (b - a) * ψ u) := by
  have hmem : ∀ s ∈ unitInterval, a + (b - a) * s ∈ unitInterval := by
    intro s hs
    have e : a + (b - a) * s = (1 - s) * a + s * b := by ring
    rw [e]
    refine ⟨add_nonneg (mul_nonneg (by linarith [hs.2]) ha.1) (mul_nonneg hs.1 hb.1), ?_⟩
    have h3 := mul_le_mul_of_nonneg_left ha.2 (show (0:ℝ) ≤ 1 - s by linarith [hs.2])
    have h4 := mul_le_mul_of_nonneg_left hb.2 hs.1
    linarith
  have hc : ContinuousOn (fun s => d.run (a + (b - a) * s)) unitInterval :=
    ((run_cont d).comp (by fun_prop)).continuousOn
  have hi : InjOn (fun s => d.run (a + (b - a) * s)) unitInterval := by
    intro s hs t ht e
    have h3 := hd (hmem s hs) (hmem t ht) e
    exact mul_left_cancel₀ (sub_ne_zero.2 hab.symm) (add_left_cancel h3)
  obtain ⟨ψ, hψ, hrun⟩ := N29_7Fin.run_ofFun hc hi
  refine ⟨ψ, hψ, fun u hu v hv e => ?_, hrun⟩
  change (Curve.ofFun _).run u = (Curve.ofFun _).run v at e
  rw [hrun u hu, hrun v hv] at e
  exact hψ.mono.injOn hu hv (hi (hψ.maps hu) (hψ.maps hv) e)

/-- The rest of a simple curve after an initial part. -/
theorem after_of_simple {c : Curve} (hc : c.Simple) {t : ℝ} (ht : t ∈ unitInterval) :
    c.after (c.part 0 t) = c.part t 1 := by
  obtain ⟨s, hs, hpre, hsuff⟩ := Classical.epsilon_spec (show ∃ d, ∃ u ∈ unitInterval,
    c.part 0 u = c.part 0 t ∧ c.part u 1 = d from ⟨c.part t 1, t, ht, rfl, rfl⟩)
  have h1 := congrArg Curve.finish hpre
  rw [N1_1J.part_finish, N1_1J.part_finish] at h1
  have h2 := hc hs ht h1
  change c.part s 1 = c.after (c.part 0 t) at hsuff
  rw [← hsuff, h2]

/-! ## A path along the segment gives a crossing -/

/-- A curve which stays in a thin tube along the segment from `i` to `0`, going down. -/
structure Thin (η : ℝ) (d : Curve) (G : ℝ → ℂ) : Prop where
  run : ∀ u ∈ unitInterval, d.run u = pt (G u)
  cont : ContinuousOn G unitInterval
  inj : InjOn G unitInterval
  top : ‖G 0 - I‖ < η / 8
  bot : G 1 = 0
  re : ∀ u ∈ unitInterval, |(G u).re| < η / 8
  down : ∀ s ∈ unitInterval, ∀ u ∈ unitInterval, s ≤ u → (G u).im ≤ (G s).im + η / 4

/-- The crossings which the construction produces. -/
def crossSet (η : ℝ) : Set Curve :=
  {u | u.Simple} ∩ {u | u.start ∈ (cupData η ∅).box.v} ∩ {u | u.finish ∈ (cupData η ∅).box.w} ∩
    {u | u.trace ⊆ pt '' {q : ℂ | |q.re| ≤ η / 2 ∧ q.im ∈ Icc (1 - 4 * η) (1 - 2 * η)}} ∩
    {u | Disjoint u.openTrace ((cupData η ∅).box.v ∪ (cupData η ∅).box.w)}

theorem crossSet_across (he : Eta η) (K : Set Curve) {u : Curve} (hu : u ∈ crossSet η) :
    (cupData η K).box.across u := by
  have h1 := he.pos
  obtain ⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩ := hu
  refine ⟨h3, h4, h5, fun p hp => ?_, h7⟩
  obtain ⟨q, ⟨hre, him⟩, rfl⟩ := h6 hp
  have h8 : |-(q.re / η)| < 1 := by
    rw [abs_neg, abs_div, abs_of_pos h1, div_lt_one h1]
    linarith
  set z : ℂ := ⟨(q.im - 1) / η + 4, -(q.re / η)⟩ with hz
  have hx : (q.im - 1) / η + 4 ∈ Icc (0:ℝ) 2 := by
    have h9 : (-4:ℝ) ≤ (q.im - 1) / η := by
      rw [le_div_iff₀ h1]
      linarith [him.1]
    have h10 : (q.im - 1) / η ≤ -2 := by
      rw [div_le_iff₀ h1]
      linarith [him.2]
    constructor <;> linarith
  refine ⟨z, ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, h8⟩, hx⟩, ?_⟩
  · show (-4:ℝ) ≤ (q.im - 1) / η + 4
    linarith [hx.1]
  · show (q.im - 1) / η + 4 ≤ 5
    linarith [hx.2]
  · show |-(q.re / η)| ≤ 4
    linarith
  show pt (boxF η z) = pt q
  congr 1
  rw [boxF_eq]
  have e1 : -(η * z.im) = q.re := by
    show -(η * -(q.re / η)) = q.re
    field_simp
  have e2 : 1 + η * (z.re - 4) = q.im := by
    show 1 + η * ((q.im - 1) / η + 4 - 4) = q.im
    field_simp
    ring
  rw [e1, e2]
  exact Complex.re_add_im q

/-- **A thin path crosses the box**, and what is left of it above the crossing stays near `i`. -/
theorem thin_rear (he : Eta η) (K : Set Curve) {d : Curve} {G : ℝ → ℂ} (h : Thin η d G) :
    let e := d.through (cupData η K).box.v
    let u := e.rev.through (cupData η K).box.w
    e = e.through (cupData η K).box.v ∧ e.finish ∈ (cupData η K).box.v ∧ u ∈ crossSet η ∧
      (cupData η K).small.follows (e.rev.after u) := by
  intro e u
  have h1 := he.pos
  have h2 := he.le
  set v := (cupData η K).box.v with hv
  set w := (cupData η K).box.w with hw
  set y : ℝ → ℝ := fun s => (G s).im with hy
  have hyc : ContinuousOn y unitInterval := Complex.continuous_im.comp_continuousOn h.cont
  have hy0 : 1 - η / 8 < y 0 := by
    have h3 := (Complex.abs_im_le_norm (G 0 - I)).trans_lt h.top
    rw [Complex.sub_im, Complex.I_im] at h3
    have := (abs_lt.1 h3).1
    show 1 - η / 8 < (G 0).im
    linarith
  have hy1 : y 1 = 0 := by simp [hy, h.bot]
  have hdinj : InjOn d.run unitInterval := by
    intro a ha b hb e
    rw [h.run a ha, h.run b hb] at e
    exact h.inj ha hb (pt_inj e)
  have hsidev : ∀ s ∈ unitInterval, (d.run s ∈ v ↔ y s = 1 - 4 * η) := by
    intro s hs
    rw [h.run s hs]
    constructor
    · intro hm
      have := line_im K hm
      simp only [hy]
      rw [this]
      ring
    · intro hm
      refine line_mem he K (x := 0) ⟨le_rfl, zero_le_two⟩ (by linarith [h.re s hs]) ?_
      change y s = _
      rw [hm]
      ring
  have hsidew : ∀ s ∈ unitInterval, (d.run s ∈ w ↔ y s = 1 - 2 * η) := by
    intro s hs
    rw [h.run s hs]
    constructor
    · intro hm
      have := line_im K hm
      simp only [hy]
      rw [this]
      ring
    · intro hm
      refine line_mem he K (x := 2) ⟨zero_le_two, le_rfl⟩ (by linarith [h.re s hs]) ?_
      change y s = _
      rw [hm]
      ring
  -- the first time on `v`
  set T1 := unitInterval ∩ y ⁻¹' {1 - 4 * η} with hT1
  have hT1c : IsCompact T1 :=
    isCompact_Icc.of_isClosed_subset (hyc.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  have hIVT : ∀ a b : ℝ, a ∈ unitInterval → b ∈ unitInterval → a ≤ b → ∀ c : ℝ,
      y b ≤ c → c ≤ y a → ∃ s ∈ Icc a b, y s = c := by
    intro a b ha hb hab c hcb hca
    have hsub : Icc a b ⊆ unitInterval := Icc_subset_Icc ha.1 hb.2
    exact intermediate_value_Icc' hab (hyc.mono hsub) ⟨hcb, hca⟩
  have hT1n : T1.Nonempty := by
    obtain ⟨s, hs, e⟩ := hIVT 0 1 unitInterval.zero_mem unitInterval.one_mem zero_le_one
      (1 - 4 * η) (by rw [hy1]; linarith) (by linarith)
    exact ⟨s, hs, e⟩
  set τ := sInf T1 with hτ
  obtain ⟨hτI, hyτ⟩ : τ ∈ T1 := hT1c.sInf_mem hT1n
  change y τ = 1 - 4 * η at hyτ
  have hτmin : ∀ s ∈ unitInterval, y s = 1 - 4 * η → τ ≤ s := fun s hs e =>
    csInf_le hT1c.bddBelow ⟨hs, e⟩
  have habove : ∀ s ∈ unitInterval, s ≤ τ → 1 - 4 * η ≤ y s := by
    intro s hs hsτ
    by_contra hc
    obtain ⟨s', hs', e⟩ := hIVT 0 s unitInterval.zero_mem hs hs.1 (1 - 4 * η)
      (le_of_lt (not_le.1 hc)) (by linarith)
    have h3 := hτmin s' ⟨hs'.1, hs'.2.trans hs.2⟩ e
    have h4 : s' = s := le_antisymm hs'.2 (hsτ.trans h3)
    rw [h4] at e
    exact hc e.ge
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτI.1 fun e => ?_
    rw [← e] at hyτ
    linarith
  have hfirst : d.firstTime v = τ := by
    refine le_antisymm (N15_3G1Cut.firstTime_le hτI ((hsidev τ hτI).2 hyτ)) ?_
    refine le_csInf (insert_nonempty _ _) ?_
    rintro s (rfl | ⟨hs, hm⟩)
    · exact hτI.2
    · exact hτmin s hs ((hsidev s hs).1 hm)
  -- the last time on `w` before it
  set T2 := Icc (0:ℝ) τ ∩ y ⁻¹' {1 - 2 * η} with hT2
  have h0τ : Icc (0:ℝ) τ ⊆ unitInterval := Icc_subset_Icc le_rfl hτI.2
  have hT2c : IsCompact T2 :=
    isCompact_Icc.of_isClosed_subset ((hyc.mono h0τ).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  have hT2n : T2.Nonempty := by
    obtain ⟨s, hs, e⟩ := hIVT 0 τ unitInterval.zero_mem hτI hτI.1 (1 - 2 * η)
      (by rw [hyτ]; linarith) (by linarith)
    exact ⟨s, hs, e⟩
  set σ := sSup T2 with hσ
  obtain ⟨hσI, hyσ⟩ : σ ∈ T2 := hT2c.sSup_mem hT2n
  change y σ = 1 - 2 * η at hyσ
  have hσU : σ ∈ unitInterval := h0τ hσI
  have hσmax : ∀ s ∈ Icc (0:ℝ) τ, y s = 1 - 2 * η → s ≤ σ := fun s hs e =>
    le_csSup hT2c.bddAbove ⟨hs, e⟩
  have hbelow : ∀ s ∈ Icc σ τ, y s ≤ 1 - 2 * η := by
    intro s hs
    by_contra hc
    have hsU : s ∈ unitInterval := ⟨hσU.1.trans hs.1, hs.2.trans hτI.2⟩
    obtain ⟨s', hs', e⟩ := hIVT s τ hsU hτI hs.2 (1 - 2 * η) (by rw [hyτ]; linarith)
      (le_of_lt (not_le.1 hc))
    have h3 := hσmax s' ⟨(hσU.1.trans hs.1).trans hs'.1, hs'.2⟩ e
    have h4 : s' = s := le_antisymm (h3.trans hs.1) hs'.1
    rw [h4] at e
    exact hc e.le
  have hστ : σ < τ := by
    refine lt_of_le_of_ne hσI.2 fun e => ?_
    rw [e, hyτ] at hyσ
    linarith
  have hσ0 : 0 < σ := by
    refine lt_of_le_of_ne hσU.1 fun e => ?_
    rw [← e] at hyσ
    linarith
  -- the initial part
  have he_eq : e = d.part 0 τ := by
    show d.part 0 (d.firstTime v) = d.part 0 τ
    rw [hfirst]
  obtain ⟨φ, hφ, hei, herun⟩ := part_run hdinj unitInterval.zero_mem hτI hτ0.ne
  rw [← he_eq] at hei herun
  simp only [zero_add, sub_zero] at herun
  have hτφ : ∀ s ∈ unitInterval, τ * s ∈ unitInterval := fun s hs =>
    ⟨mul_nonneg hτI.1 hs.1, mul_le_one₀ hτI.2 hs.1 hs.2⟩
  have hefirst : e.firstTime v = 1 := by
    refine le_antisymm (N2_9.firstTime_le_one _ _) ?_
    refine le_csInf (insert_nonempty _ _) ?_
    rintro s (rfl | ⟨hs, hm⟩)
    · exact le_rfl
    rw [herun s hs] at hm
    have hm' := hτmin _ (hτφ _ (hφ.maps hs)) ((hsidev _ (hτφ _ (hφ.maps hs))).1 hm)
    have h3 : 1 ≤ φ s := by
      by_contra hc
      have := mul_lt_mul_of_pos_left (not_le.1 hc) hτ0
      linarith
    have h4 : φ s = φ 1 := by rw [hφ.one]; exact le_antisymm (hφ.maps hs).2 h3
    exact (hφ.mono.injOn hs unitInterval.one_mem h4).ge
  have hee : e = e.through v := by
    show e = e.part 0 (e.firstTime v)
    rw [hefirst, StrongMarkov.part_zero_one']
  have hefin : e.finish ∈ v := by
    show e.run 1 ∈ v
    rw [herun 1 unitInterval.one_mem, hφ.one, mul_one]
    exact (hsidev τ hτI).2 hyτ
  -- the reversal
  obtain ⟨φ', hφ', hri, hrrun⟩ := part_run hei unitInterval.one_mem unitInterval.zero_mem
    one_ne_zero
  change InjOn e.rev.run unitInterval at hri
  change ∀ u ∈ unitInterval, e.rev.run u = e.run (1 + (0 - 1) * φ' u) at hrrun
  set g : ℝ → ℝ := fun x => τ * φ (1 - φ' x) with hg
  have h1m : ∀ x ∈ unitInterval, 1 - φ' x ∈ unitInterval := fun x hx =>
    ⟨by linarith [(hφ'.maps hx).2], by linarith [(hφ'.maps hx).1]⟩
  have hgrun : ∀ x ∈ unitInterval, e.rev.run x = d.run (g x) := by
    intro x hx
    have e1 : 1 + (0 - 1) * φ' x = 1 - φ' x := by ring
    rw [hrrun x hx, e1, herun _ (h1m x hx)]
  have hgI : ∀ x ∈ unitInterval, g x ∈ unitInterval := fun x hx =>
    hτφ _ (hφ.maps (h1m x hx))
  have hganti : StrictAntiOn g unitInterval := by
    intro a ha b hb hab
    refine mul_lt_mul_of_pos_left (hφ.mono (h1m b hb) (h1m a ha) ?_) hτ0
    have := hφ'.mono ha hb hab
    linarith
  have hgc : ContinuousOn g unitInterval := by
    refine continuousOn_const.mul (hφ.cont.comp (continuousOn_const.sub hφ'.cont) fun x hx => ?_)
    exact h1m x hx
  have hg0 : g 0 = τ := by
    simp only [hg, hφ'.zero, sub_zero, hφ.one, mul_one]
  have hg1 : g 1 = 0 := by
    simp only [hg, hφ'.one, sub_self, hφ.zero, mul_zero]
  obtain ⟨tw, htw, hgtw⟩ : ∃ t ∈ Icc (0:ℝ) 1, g t = σ := by
    exact intermediate_value_Icc' zero_le_one hgc ⟨by rw [hg1]; exact hσU.1,
      by rw [hg0]; exact hστ.le⟩
  have htw0 : 0 < tw := by
    refine lt_of_le_of_ne htw.1 fun e => ?_
    rw [← e, hg0] at hgtw
    exact hστ.ne' hgtw
  have htw1 : tw < 1 := by
    refine lt_of_le_of_ne htw.2 fun e => ?_
    rw [e, hg1] at hgtw
    exact hσ0.ne hgtw
  have hgle : ∀ x ∈ unitInterval, g x ∈ Icc (0:ℝ) τ := fun x hx => by
    refine ⟨(hgI x hx).1, ?_⟩
    have := hganti.antitoneOn unitInterval.zero_mem hx hx.1
    rwa [hg0] at this
  have hrfirst : e.rev.firstTime w = tw := by
    refine le_antisymm (N15_3G1Cut.firstTime_le htw ?_) ?_
    · rw [hgrun tw htw, hgtw]
      exact (hsidew σ hσU).2 hyσ
    refine le_csInf (insert_nonempty _ _) ?_
    rintro s (rfl | ⟨hs, hm⟩)
    · exact htw.2
    rw [hgrun s hs] at hm
    have h3 := hσmax _ (hgle s hs) ((hsidew _ (hgI s hs)).1 hm)
    by_contra hc
    have := hganti hs htw (not_le.1 hc)
    rw [hgtw] at this
    linarith
  have hu_eq : u = e.rev.part 0 tw := by
    show e.rev.part 0 (e.rev.firstTime w) = e.rev.part 0 tw
    rw [hrfirst]
  obtain ⟨φ'', hφ'', hui, hurun⟩ := part_run hri unitInterval.zero_mem htw htw0.ne
  rw [← hu_eq] at hui hurun
  simp only [zero_add, sub_zero] at hurun
  have htφ : ∀ x ∈ unitInterval, tw * φ'' x ∈ unitInterval := fun x hx =>
    ⟨mul_nonneg htw.1 (hφ''.maps hx).1, mul_le_one₀ htw.2 (hφ''.maps hx).1 (hφ''.maps hx).2⟩
  have hugrun : ∀ x ∈ unitInterval, u.run x = d.run (g (tw * φ'' x)) := fun x hx => by
    rw [hurun x hx, hgrun _ (htφ x hx)]
  have hurange : ∀ x ∈ unitInterval, g (tw * φ'' x) ∈ Icc σ τ := fun x hx => by
    refine ⟨?_, (hgle _ (htφ x hx)).2⟩
    have := hganti.antitoneOn (htφ x hx) htw
      (mul_le_of_le_one_right htw.1 (hφ''.maps hx).2)
    rwa [hgtw] at this
  have hu0 : u.start = d.run τ := by
    show u.run 0 = d.run τ
    rw [hugrun 0 unitInterval.zero_mem, hφ''.zero, mul_zero, hg0]
  have hu1 : u.finish = d.run σ := by
    show u.run 1 = d.run σ
    rw [hugrun 1 unitInterval.one_mem, hφ''.one, mul_one, hgtw]
  have hucross : u ∈ crossSet η := by
    refine ⟨⟨⟨⟨hui, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · show u.start ∈ v
      rw [hu0]
      exact (hsidev τ hτI).2 hyτ
    · show u.finish ∈ w
      rw [hu1]
      exact (hsidew σ hσU).2 hyσ
    · rintro _ ⟨x, hx, rfl⟩
      have hr := hurange x hx
      have hrU : g (tw * φ'' x) ∈ unitInterval := hgI _ (htφ x hx)
      rw [hugrun x hx, h.run _ hrU]
      refine ⟨_, ⟨?_, habove _ hrU hr.2, hbelow _ hr⟩, rfl⟩
      linarith [h.re _ hrU]
    · refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ hm
      have hx' := Ioo_subset_Icc_self hx
      have hr := hurange x hx'
      have hrU : g (tw * φ'' x) ∈ unitInterval := hgI _ (htφ x hx')
      have hφx := hφ''.maps' hx
      have htx : tw * φ'' x ∈ unitInterval := htφ x hx'
      have hσr : σ < g (tw * φ'' x) := by
        have := hganti htx htw (mul_lt_of_lt_one_right htw0 hφx.2)
        rwa [hgtw] at this
      have hrτ : g (tw * φ'' x) < τ := by
        have := hganti unitInterval.zero_mem htx (mul_pos htw0 hφx.1)
        rwa [hg0] at this
      rw [hugrun x hx'] at hm
      rcases hm with hm | hm
      · have h3 := hτmin _ hrU ((hsidev _ hrU).1 hm)
        linarith
      · have h3 := hσmax _ ⟨hrU.1, hr.2⟩ ((hsidew _ hrU).1 hm)
        linarith
  refine ⟨hee, hefin, hucross, ?_⟩
  -- the rest
  have hafter : e.rev.after u = e.rev.part tw 1 := by
    rw [hu_eq]
    exact after_of_simple hri htw
  have htrace : (e.rev.after u).trace ⊆ pt '' {q : ℂ | ‖q - I‖ < 7 / 2 * η} := by
    rw [hafter, N15_1.trace_part _ htw.1 htw.2 le_rfl]
    rintro _ ⟨x, hx, rfl⟩
    have hxU : x ∈ unitInterval := ⟨htw.1.trans hx.1, hx.2⟩
    have hrU : g x ∈ unitInterval := hgI x hxU
    have hle : g x ≤ σ := by
      have := hganti.antitoneOn htw hxU hx.1
      rwa [hgtw] at this
    rw [hgrun x hxU, h.run _ hrU]
    refine ⟨_, ?_, rfl⟩
    have h3 := h.down _ hrU σ hσU hle
    have h4 := h.down 0 unitInterval.zero_mem _ hrU hrU.1
    change y σ ≤ y (g x) + η / 4 at h3
    change y (g x) ≤ y 0 + η / 4 at h4
    have h5 : y 0 < 1 + η / 8 := by
      have h6 := (Complex.abs_im_le_norm (G 0 - I)).trans_lt h.top
      rw [Complex.sub_im, Complex.I_im] at h6
      have := (abs_lt.1 h6).2
      show (G 0).im < 1 + η / 8
      linarith
    have h7 : |y (g x) - 1| ≤ 9 / 4 * η := by
      rw [abs_le]
      constructor <;> linarith
    show ‖G (g x) - I‖ < 7 / 2 * η
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    rw [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, sub_zero]
    change |(G (g x)).re| + |y (g x) - 1| < 7 / 2 * η
    linarith [h.re _ hrU]
  have hn : (cupData η K).small.n = 1 := rfl
  refine ⟨fun i => (i:ℝ), ⟨by simp, by simp [hn], fun i _ => by simp⟩, fun i hi => ?_⟩
  rw [hn, Nat.lt_one_iff] at hi
  subst hi
  simp only [Nat.cast_zero, Nat.zero_add, Nat.cast_one, StrongMarkov.part_zero_one']
  exact htrace

/-! ## The tube along the segment -/

theorem chart_value (p : Sph) : cup p = pt ((cup p).elim 0 id) := by
  induction p using OnePoint.rec <;> rfl

/-- The chart of the fixed chord. -/
theorem fix_cont : ContinuousOn (cup ∘ exchange) (closure half) :=
  cup_cont.comp exchange_cont.continuousOn exchange_maps

theorem fix_inj : InjOn (cup ∘ exchange) (closure half) := fun p hp q hq e => by
  have h3 := cup_inj (exchange_maps hp) (exchange_maps hq) e
  rw [← N3_2.exchange_exchange p, h3, N3_2.exchange_exchange]

theorem exchange_inf : exchange pole = pt 0 := by
  show pt ((((-1 : ℝ)) : ℂ) * 0) = _
  rw [mul_zero]

/-- The image of the imaginary axis is the segment from `i` to `0`. -/
theorem fix_axis {a : ℝ} (ha : 0 ≤ a) :
    ∃ y : ℝ, (cup ∘ exchange) (pt (I * a)) = pt (I * y) := by
  rcases ha.lt_or_eq with h3 | h3
  swap
  · refine ⟨1, ?_⟩
    have e : exchange (pt 0) = pole := by
      show dilation (-1) (if (0:ℂ) = 0 then pole else pt (0:ℂ)⁻¹) = pole
      rw [if_pos rfl]
      rfl
    show cup (exchange (pt (I * a))) = _
    rw [← h3, Complex.ofReal_zero, mul_zero, e, cup_pole, Complex.ofReal_one, mul_one]
  have h4 : I * (a:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 h3.ne')
  have e : -(I * (a:ℂ))⁻¹ = I * ((a⁻¹ : ℝ):ℂ) := by
    rw [mul_inv, Complex.inv_I]
    push_cast
    ring
  show ∃ y : ℝ, cup (exchange (pt (I * a))) = pt (I * y)
  rw [exchange_pt_ne h4, e, cup_pt]
  set z : ℂ := I * ((a⁻¹ : ℝ):ℂ) with hz
  have hzi : 0 < z.im := by simp [hz, h3]
  set c := cupF z with hc
  have hcD : c ∈ HD := cupF_mem_HD hzi
  have hc' : -conj c ∈ HD := by
    refine ⟨?_, ?_⟩
    · rw [norm_neg, Complex.norm_conj]
      exact hcD.1
    · simpa using hcD.2
  have e1 : hF (-conj c) = -conj (hF c) := by
    unfold hF
    rw [map_div₀, map_mul, map_add, map_one, map_pow, map_ofNat]
    rw [neg_sq]
    ring
  have e2 : hF c = z := hF_cupF hzi.le
  have e3 : -conj z = z := by simp [hz]
  have e4 : -conj c = c := by
    have h5 := cupF_hF hc'
    rw [e1, e2, e3] at h5
    exact h5.symm
  refine ⟨c.im, ?_⟩
  have h6 : c.re = 0 := by
    have h7 := congrArg Complex.re e4
    rw [Complex.neg_re, Complex.conj_re] at h7
    linarith
  congr 1
  exact Complex.ext (by simp [h6]) (by simp)

/-- **A thin tube of chords**: its chords run down the segment. -/
theorem tube_thin (h11 : TubeMass) (he : Eta η) {k : ℝ} (hk : ordinary k) :
    ∃ T : Tube, 0 < ((chordal k Word.bare)
        {c : Curve | c.finish = pole ∧ T.follows (c.map (cup ∘ exchange))}) ∧
      ∀ c : Curve, c.Simple → c.trace ⊆ closure half → c.finish = pole →
        T.follows (c.map (cup ∘ exchange)) → ∃ G, Thin η (c.map (cup ∘ exchange)) G := by
  have h1 := he.pos
  have h2 := he.le
  set f : SphereMap := cup ∘ exchange with hf
  set n : ℕ := ⌈16 / η⌉₊ with hn
  have h16 : (0:ℝ) < 16 / η := by positivity
  have hn0 : 0 < n := Nat.ceil_pos.2 h16
  have hnR : (0:ℝ) < n := Nat.cast_pos.2 hn0
  have hninv : 1 / (n:ℝ) ≤ η / 16 := by
    have h3 : 16 / η ≤ n := Nat.le_ceil _
    rw [div_le_iff₀ h1] at h3
    rw [div_le_iff₀ hnR]
    linarith
  set yy : ℕ → ℝ := fun i => 1 - (i:ℝ) / n with hyy
  set T : Tube := ⟨n, fun i => pt '' ball (I * (yy i : ℂ)) (η / 8)⟩ with hT
  have hTv : T.valid := ⟨hn0, fun i _ => OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball⟩
  -- the values of the chart, read on the disk
  set Hm : ℂ → ℂ := fun m => (f (Ez I m)).elim 0 id with hHm
  have hI : (0:ℝ) < I.im := by simp
  have hHpt : ∀ m, f (Ez I m) = pt (Hm m) := fun m => chart_value _
  have hHc : ContinuousOn Hm (closedBall 0 1) := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 ?_
    have e : (pt ∘ Hm) = fun m => f (Ez I m) := funext fun m => (hHpt m).symm
    change ContinuousOn (pt ∘ Hm) _
    rw [e]
    exact fix_cont.comp (Ez_cont hI).continuousOn fun m hm =>
      Ez_mem hI.le (mem_closedBall_zero_iff.1 hm)
  obtain ⟨δ1, hδ1, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous hHc) (η / 16) (by positivity)
  set δ : ℝ := δ1 / 10 with hδ
  -- the trail in the half plane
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
  set G0 : ℝ → ℂ := fun u => (f (c''.run u)).elim 0 id with hG0
  have hG0pt : ∀ u, f (c''.run u) = pt (G0 u) := fun u => chart_value _
  have hG0H : ∀ u ∈ unitInterval, G0 u = Hm (mob I (c''.run u)) := by
    intro u hu
    refine pt_inj ?_
    rw [← hG0pt, ← hHpt, Ez_mob hI (hcpart u hu)]
  have hG0c : ContinuousOn G0 unitInterval := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 ?_
    have e : (pt ∘ G0) = fun u => f (c''.run u) := funext fun u => (hG0pt u).symm
    change ContinuousOn (pt ∘ G0) _
    rw [e]
    exact fix_cont.comp (run_cont c'').continuousOn hcpart
  have hG0i : InjOn G0 unitInterval := by
    intro a ha b hb e
    have h3 := congrArg pt e
    rw [← hG0pt, ← hG0pt] at h3
    exact hci ha hb (fix_inj (hcpart a ha) (hcpart b hb) h3)
  have hG0ax : ∀ u ∈ unitInterval, ∃ y : ℝ, G0 u = I * y := by
    intro u hu
    have h3 := hφ.maps hu
    have h4 : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → ∃ y : ℝ, f (Ez I (x:ℂ)) = pt (I * y) := by
      intro x hx1 hx2
      rcases hx2.lt_or_eq with h5 | h5
      · have h6 : ((x:ℂ)) ≠ 1 := fun e => h5.ne (Complex.ofReal_injective
          (by rw [e, Complex.ofReal_one]))
        have h7 : (0:ℝ) < 1 - x := by linarith
        obtain ⟨y, hy⟩ := fix_axis (a := (1 + x) / (1 - x)) (div_nonneg (by linarith) h7.le)
        refine ⟨y, ?_⟩
        rw [Ez_of_ne h6, ← hy]
        congr 2
        rw [Complex.conj_I]
        push_cast
        ring
      · refine ⟨0, ?_⟩
        rw [h5, Complex.ofReal_one, Ez_one, Complex.ofReal_zero, mul_zero]
        have e : exchange pole = pt 0 := exchange_inf
        show cup (exchange pole) = pt 0
        rw [e, cup_pt, cupF_zero]
    obtain ⟨y, hy⟩ := h4 (2 * φ u - 1) (by linarith [h3.1]) (by linarith [h3.2])
    refine ⟨y, pt_inj ?_⟩
    rw [← hG0pt, hrun u hu]
    exact hy
  set yg : ℝ → ℝ := fun u => (G0 u).im with hyg
  have hygc : ContinuousOn yg unitInterval := Complex.continuous_im.comp_continuousOn hG0c
  have hGyg : ∀ u ∈ unitInterval, G0 u = I * (yg u : ℂ) := by
    intro u hu
    obtain ⟨y, hy⟩ := hG0ax u hu
    have : yg u = y := by simp [hyg, hy]
    rw [this, hy]
  have hygi : InjOn yg unitInterval := by
    intro a ha b hb e
    exact hG0i ha hb (by rw [hGyg a ha, hGyg b hb, e])
  have hyg0 : yg 0 = 1 := by
    have e : G0 0 = I := by
      refine pt_inj ?_
      rw [← hG0pt, show c''.run 0 = pt 0 from hmid.1.1]
      have e0 : exchange (pt 0) = pole := by
        show dilation (-1) (if (0:ℂ) = 0 then pole else pt (0:ℂ)⁻¹) = pole
        rw [if_pos rfl]
        rfl
      show cup (exchange (pt 0)) = pt I
      rw [e0, cup_pole]
    simp [hyg, e]
  have hyg1 : yg 1 = 0 := by
    have e : G0 1 = 0 := by
      refine pt_inj ?_
      rw [← hG0pt, show c''.run 1 = pole from hmid.1.2.1]
      have e0 : exchange pole = pt 0 := exchange_inf
      show cup (exchange pole) = pt 0
      rw [e0, cup_pt, cupF_zero]
    simp [hyg, e]
  have hyga : StrictAntiOn yg unitInterval :=
    hygc.strictAntiOn_of_injOn_Icc zero_le_one (by rw [hyg0, hyg1]; norm_num) hygi
  have hyyI : ∀ i ≤ n, yy i ∈ Icc (0:ℝ) 1 := by
    intro i hi
    have h3 : (i:ℝ) / n ≤ 1 := (div_le_one hnR).2 (Nat.cast_le.2 hi)
    have h4 : 0 ≤ (i:ℝ) / n := by positivity
    constructor <;> simp only [hyy] <;> linarith
  have hex : ∀ i : ℕ, ∃ u ∈ unitInterval, yg u = yy (min i n) := by
    intro i
    have h3 := hyyI _ (min_le_right i n)
    exact intermediate_value_Icc' zero_le_one hygc ⟨by rw [hyg1]; exact h3.1,
      by rw [hyg0]; exact h3.2⟩
  choose a haI hay using hex
  have ha0 : a 0 = 0 := by
    refine hygi (haI 0) unitInterval.zero_mem ?_
    rw [hay, hyg0, Nat.zero_min]
    simp [hyy]
  have han : a n = 1 := by
    refine hygi (haI n) unitInterval.one_mem ?_
    rw [hay, hyg1, min_self]
    simp only [hyy]
    rw [div_self hnR.ne', sub_self]
  have hastep : ∀ i < n, a i ≤ a (i + 1) ∧ yg (a i) = yy i ∧ yg (a (i + 1)) = yy (i + 1) := by
    intro i hi
    have e1 : yg (a i) = yy i := by rw [hay, min_eq_left hi.le]
    have e2 : yg (a (i + 1)) = yy (i + 1) := by rw [hay, min_eq_left (Nat.succ_le_of_lt hi)]
    refine ⟨?_, e1, e2⟩
    refine (hyga.le_iff_ge (haI (i + 1)) (haI i)).1 ?_
    rw [e1, e2]
    simp only [hyy]
    have h3 : (i:ℝ) / n ≤ ((i + 1 : ℕ) : ℝ) / n :=
      div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ i)) hnR.le
    linarith
  have hyystep : ∀ i : ℕ, yy i - yy (i + 1) = 1 / n := by
    intro i
    simp only [hyy]
    push_cast
    ring
  have hcum : ∀ (s : Side) (x : ℝ), Word.bare.cum s x = 0 := by
    intro s x
    rw [cum_eq]
    cases s <;> simp [Word.bare, Word.atSide, Side.select]
  -- the room
  have hroom : T.room fixedStage (fun _ => 0) δ := by
    refine ⟨1, one_pos, fun s x _ => ⟨fun _ => hcum s x, fun _ => hcum s x⟩, c'', a, hmid,
      ⟨ha0, han, fun i hi => (hastep i hi).1⟩, fun i hi z hz p hp => ?_⟩
    obtain ⟨hai, e1, e2⟩ := hastep i hi
    have haiI := haI i
    have haiI' := haI (i + 1)
    have htr : (c''.part (a i) (a (i + 1))).trace = c''.run '' Icc (a i) (a (i + 1)) :=
      N15_1.trace_part c'' haiI.1 hai haiI'.2
    rw [htr] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    have huI : u ∈ unitInterval := ⟨haiI.1.trans hu.1, hu.2.trans haiI'.2⟩
    obtain ⟨hps, hpc⟩ := hp
    have hdil : dilation 1 p = p := by
      induction p using OnePoint.rec with
      | infty => rfl
      | coe q =>
        show pt (((1:ℝ):ℂ) * q) = pt q
        rw [Complex.ofReal_one, one_mul]
    show f (dilation 1 p) ∈ pt '' ball (I * (yy i : ℂ)) (η / 8)
    rw [hdil]
    have hmz := mob_norm_le hI (hcpart u huI)
    have hmp := mob_norm_le hI hpc
    have hmm := mob_mod (ζ := I) Complex.norm_I one_pos (by simp) (hcpart u huI) hpc
    have h3 : ‖mob I (c''.run u) - mob I p‖ < δ1 := by
      refine hmm.trans_lt ?_
      have h4 : sdist (c''.run u) p < δ := hps
      have e5 : (9:ℝ) / 1 ^ 2 = 9 := by norm_num
      rw [e5]
      have : δ = δ1 / 10 := hδ
      linarith
    have h5 := huc _ (mem_closedBall_zero_iff.2 hmz) _ (mem_closedBall_zero_iff.2 hmp)
      (by rwa [dist_eq_norm])
    rw [dist_eq_norm] at h5
    have h6 : Hm (mob I p) = (f p).elim 0 id := by
      simp only [hHm]
      rw [Ez_mob hI hpc]
    refine ⟨(f p).elim 0 id, ?_, (chart_value _).symm⟩
    rw [mem_ball, dist_eq_norm, ← h6]
    have h7 : ‖G0 u - I * (yy i : ℂ)‖ ≤ 1 / n := by
      have hge : yy (i + 1) ≤ yg u := by
        rw [← e2]
        exact hyga.antitoneOn huI haiI' hu.2
      have hle : yg u ≤ yy i := by
        rw [← e1]
        exact hyga.antitoneOn haiI huI hu.1
      rw [hGyg u huI, ← mul_sub, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_le]
      have := hyystep i
      constructor
      · linarith
      · have h8 : (0:ℝ) ≤ 1 / n := by positivity
        linarith
    rw [← hG0H u huI] at h5
    have h9 := norm_sub_le_norm_sub_add_norm_sub (Hm (mob I p)) (G0 u) (I * (yy i : ℂ))
    rw [norm_sub_rev (Hm (mob I p)) (G0 u)] at h9
    linarith
  obtain ⟨pm, hpm, hbound⟩ := h11 k δ 1 hk (by positivity) one_pos n (fun _ => 0)
    (fun _ => by norm_num)
  have hmass := hbound fixedStage T good_fixed (bdd_fixed zero_le_one) hTv le_rfl hroom
  refine ⟨T, ?_, fun c hcs hct hcf hfol => ?_⟩
  · rw [pos_iff_ne_zero]
    intro h0
    have e : T.complete fixedStage k = 0 := by
      show Measure.map (fun c : Curve => c.map f) ((chordal k Word.bare).restrict
        {c | c.finish = pole ∧ T.follows (c.map f)}) = 0
      rw [Measure.restrict_eq_zero.2 h0, Measure.map_zero]
    rw [e] at hmass
    simp only [measureReal_def, Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero] at hmass
    linarith
  -- the chords of the tube
  have hcrc : ContinuousOn (f ∘ c.run) unitInterval :=
    fix_cont.comp (run_cont c).continuousOn fun u hu => hct ⟨u, hu, rfl⟩
  have hcri : InjOn (f ∘ c.run) unitInterval := fun a ha b hb e =>
    hcs ha hb (fix_inj (hct ⟨a, ha, rfl⟩) (hct ⟨b, hb, rfl⟩) e)
  obtain ⟨ψ, hψ, hdrun⟩ := N29_7Fin.run_ofFun hcrc hcri
  set d := c.map f with hd
  change ∀ u ∈ unitInterval, d.run u = f (c.run (ψ u)) at hdrun
  set G : ℝ → ℂ := fun u => (d.run u).elim 0 id with hG
  have hGpt : ∀ u ∈ unitInterval, d.run u = pt (G u) := by
    intro u hu
    have e : d.run u = cup (exchange (c.run (ψ u))) := hdrun u hu
    have e2 : G u = (cup (exchange (c.run (ψ u)))).elim 0 id := by
      simp only [hG]
      rw [e]
    rw [e, e2]
    exact chart_value _
  obtain ⟨b, ⟨hb0, hb1, hbm⟩, hbf⟩ := hfol
  have hTn : T.n = n := rfl
  have hbmono : ∀ i j : ℕ, i ≤ j → j ≤ n → b i ≤ b j := by
    intro i j hij
    induction hij with
    | refl => exact fun _ => le_rfl
    | @step j _ ih =>
      intro hj
      exact (ih (Nat.le_of_succ_le hj)).trans (hbm j (hTn ▸ Nat.lt_of_succ_le hj))
  have hbI : ∀ i ≤ n, b i ∈ unitInterval := by
    intro i hi
    refine ⟨?_, ?_⟩
    · rw [← hb0]
      exact hbmono 0 i (Nat.zero_le i) hi
    · rw [← hb1]
      exact hbmono i n hi le_rfl
  have hfind : ∀ s ∈ unitInterval, ∃ i < n, s ∈ Icc (b i) (b (i + 1)) ∧
      ∀ j < n, s ≤ b (j + 1) → i ≤ j := by
    intro s hs
    have hex : ∃ i, s ≤ b (i + 1) := by
      refine ⟨n - 1, ?_⟩
      rw [Nat.sub_add_cancel hn0]
      rw [← hTn, hb1]
      exact hs.2
    have hm : s ≤ b (Nat.find hex + 1) := Nat.find_spec hex
    have hlt : Nat.find hex < n := by
      have h3 : Nat.find hex ≤ n - 1 := by
        refine Nat.find_le ?_
        rw [Nat.sub_add_cancel hn0, ← hTn, hb1]
        exact hs.2
      omega
    refine ⟨Nat.find hex, hlt, ⟨?_, hm⟩, fun j _ hj => Nat.find_le hj⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, hb0]
      exact hs.1
    · have h3 := Nat.find_min hex (Nat.sub_lt h0 one_pos)
      rw [Nat.sub_add_cancel (show 1 ≤ Nat.find hex from h0)] at h3
      exact le_of_lt (not_le.1 h3)
  have hnear : ∀ i < n, ∀ s ∈ Icc (b i) (b (i + 1)), ‖G s - I * (yy i : ℂ)‖ < η / 8 := by
    intro i hi s hs
    have h3 := hbf i (hTn ▸ hi)
    have h4 := hbI i hi.le
    have h5 := hbI (i + 1) (Nat.succ_le_of_lt hi)
    have h6 : (d.part (b i) (b (i + 1))).trace = d.run '' Icc (b i) (b (i + 1)) :=
      N15_1.trace_part d h4.1 (hbm i (hTn ▸ hi)) h5.2
    rw [h6] at h3
    have hsI : s ∈ unitInterval := ⟨h4.1.trans hs.1, hs.2.trans h5.2⟩
    obtain ⟨q, hq, e⟩ := h3 ⟨s, hs, rfl⟩
    rw [hGpt s hsI] at e
    rw [pt_inj e, mem_ball, dist_eq_norm] at hq
    exact hq
  have hη16 : ∀ i : ℕ, i < n → (I * (yy i : ℂ)).re = 0 := fun i _ => by simp
  refine ⟨G, hGpt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 ?_
    refine (run_cont d).continuousOn.congr fun u hu => ?_
    exact (hGpt u hu).symm
  · intro u hu v hv e
    have h3 := congrArg pt e
    rw [← hGpt u hu, ← hGpt v hv, hdrun u hu, hdrun v hv] at h3
    exact hψ.mono.injOn hu hv (hcri (hψ.maps hu) (hψ.maps hv) h3)
  · have h3 := hnear 0 hn0 0 ⟨hb0.le, by rw [← hb0]; exact hbm 0 (hTn ▸ hn0)⟩
    have e : I * ((yy 0 : ℝ) : ℂ) = I := by simp [hyy]
    rwa [e] at h3
  · refine pt_inj ?_
    rw [← hGpt 1 unitInterval.one_mem, hdrun 1 unitInterval.one_mem, hψ.one]
    have e : c.run 1 = pole := hcf
    rw [e]
    have e0 : exchange pole = pt 0 := exchange_inf
    show cup (exchange pole) = pt 0
    rw [e0, cup_pt, cupF_zero]
  · intro u hu
    obtain ⟨i, hi, hs, -⟩ := hfind u hu
    have h3 := (Complex.abs_re_le_norm (G u - I * (yy i : ℂ))).trans_lt (hnear i hi u hs)
    rwa [Complex.sub_re, hη16 i hi, sub_zero] at h3
  · intro s hs u hu hsu
    obtain ⟨i, hi, hsi, himin⟩ := hfind s hs
    obtain ⟨j, hj, huj, -⟩ := hfind u hu
    have hij : i ≤ j := himin j hj (hsu.trans huj.2)
    have h3 := (Complex.abs_im_le_norm (G s - I * (yy i : ℂ))).trans_lt (hnear i hi s hsi)
    have h4 := (Complex.abs_im_le_norm (G u - I * (yy j : ℂ))).trans_lt (hnear j hj u huj)
    have e : ∀ i : ℕ, (I * (yy i : ℂ)).im = yy i := fun i => by simp
    rw [Complex.sub_im, e] at h3 h4
    have h5 : yy j ≤ yy i := by
      simp only [hyy]
      have : (i:ℝ) / n ≤ (j:ℝ) / n := div_le_div_of_nonneg_right (Nat.cast_le.2 hij) hnR.le
      linarith
    linarith [(abs_lt.1 h3).1, (abs_lt.1 h4).2]

/-! ## The mass -/

theorem measurable_run_at (q : ℝ) : Measurable fun c : Curve => c.run q := by
  have e : (fun c : Curve => c.run q) = fun c => (c.part q 1).start := by
    funext c
    rw [N1_1J.part_start]
  rw [e]
  exact N1_1.measurable_start.comp (CurveMeas.measurable_part.comp
    (measurable_id.prodMk (measurable_const.prodMk measurable_const)))

theorem meas_crossSet (he : Eta η) : MeasurableSet (crossSet η) := by
  haveI := CurveMeas.sph_borel
  have hv : IsClosed (cupData η ∅).box.v := line_closed he ∅ 0
  have hw : IsClosed (cupData η ∅).box.w := line_closed he ∅ 2
  refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter
    N4_5I.measurableSet_simple (N1_1.measurable_start hv.measurableSet))
    (N1_1.measurable_finish hw.measurableSet)) ?_) ?_
  · set C := pt '' {q : ℂ | |q.re| ≤ η / 2 ∧ q.im ∈ Icc (1 - 4 * η) (1 - 2 * η)} with hC
    have hCc : IsClosed C := by
      refine (IsCompact.image ?_ pt_cont).isClosed
      refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · exact (isClosed_le Complex.continuous_re.abs continuous_const).inter
          (isClosed_Icc.preimage Complex.continuous_im)
      · refine (isBounded_closedBall (x := (0:ℂ)) (r := η / 2 + 2)).subset fun q hq => ?_
        rw [mem_closedBall_zero_iff]
        refine (Complex.norm_le_abs_re_add_abs_im q).trans ?_
        have h3 : |q.im| ≤ 2 := by
          rw [abs_le]
          constructor <;> linarith [hq.2.1, hq.2.2, he.le, he.pos]
        linarith [hq.1]
    have e : {u : Curve | u.trace ⊆ C} =
        ⋂ q ∈ {q : ℚ | (q:ℝ) ∈ unitInterval}, {u : Curve | u.run q ∈ C} := by
      ext u
      simp only [mem_iInter, mem_setOf_eq]
      constructor
      · exact fun h q hq => h ⟨_, hq, rfl⟩
      · rintro h _ ⟨x, hx, rfl⟩
        have hcl : x ∈ closure (Ioo (0:ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) := by
          have h3 : x ∈ closure (Ioo (0:ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
          exact closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo)
            isClosed_closure h3
        have h4 : closure (Ioo (0:ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) ⊆ u.run ⁻¹' C := by
          refine closure_minimal ?_ (hCc.preimage (run_cont u))
          rintro _ ⟨hr, q, rfl⟩
          exact h q (Ioo_subset_Icc_self hr)
        exact h4 hcl
    rw [e]
    exact MeasurableSet.biInter (to_countable _) fun q _ =>
      measurable_run_at q hCc.measurableSet
  · set A := (cupData η ∅).box.v ∪ (cupData η ∅).box.w with hA
    have hAc : IsClosed A := hv.union hw
    have e : {u : Curve | Disjoint u.openTrace A} = ⋂ n : ℕ,
        {u : Curve | ∃ z ∈ Icc (1 / ((n:ℝ) + 2)) (1 - 1 / ((n:ℝ) + 2)) ×ˢ ({0} : Set ℝ),
          (u.run z.1, u.run z.2) ∈ A ×ˢ (univ : Set Sph)}ᶜ := by
      ext u
      simp only [mem_iInter, mem_compl_iff, mem_setOf_eq]
      constructor
      · rintro h n ⟨z, hz, hm⟩
        have h3 : (0:ℝ) < 1 / ((n:ℝ) + 2) := by positivity
        exact disjoint_left.1 h ⟨z.1, ⟨h3.trans_le hz.1.1, by linarith [hz.1.2]⟩, rfl⟩ hm.1
      · intro h
        refine disjoint_left.2 ?_
        rintro _ ⟨x, hx, rfl⟩ hm
        have h3 : (0:ℝ) < min x (1 - x) := lt_min hx.1 (by linarith [hx.2])
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt h3
        have h4 : 1 / ((n:ℝ) + 2) ≤ min x (1 - x) := by
          refine le_trans ?_ hn.le
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        refine h n ⟨(x, 0), ⟨⟨h4.trans (min_le_left _ _), ?_⟩, rfl⟩, hm, mem_univ _⟩
        show x ≤ 1 - 1 / ((n:ℝ) + 2)
        linarith [h4.trans (min_le_right x (1 - x))]
    rw [e]
    refine MeasurableSet.iInter fun n => MeasurableSet.compl ?_
    exact N4_5I.meas_exists (isCompact_Icc.prod isCompact_singleton) (hAc.prod isClosed_univ)

theorem meas_thr {A : Set Sph} (hA : IsClosed A) : Measurable fun c : Curve => c.through A :=
  N2_9.measurable_through hA

attribute [-instance] curveTopology in
/-- **The front of the example has positive mass**: for some compact set of crossings. -/
theorem base_pos (h11 : TubeMass) (he : Eta η) {k : ℝ} (hk : ordinary k) :
    ∃ K : Set Curve, compactCurves K ∧ (∀ c ∈ K, (cupData η K).box.across c) ∧
      0 < (cupData η K).base k univ := by
  have hv : IsClosed (cupData η ∅).box.v := line_closed he ∅ 0
  have hw : IsClosed (cupData η ∅).box.w := line_closed he ∅ 2
  set f : SphereMap := cup ∘ exchange with hf
  set μ := chordal k Word.bare with hμ
  have hord : Word.bare.ordered := good_fixed.1.1
  have hleg : Word.bare.legal := by
    refine ⟨hord, fun s r _ => ?_⟩
    have e : Word.bare.cum s r = 0 := by
      rw [cum_eq]
      cases s <;> simp [Word.bare, Word.atSide, Side.select]
    rw [e]
    norm_num
  haveI : IsProbabilityMeasure μ := StageLaw.isProbabilityMeasure_chordal hk.1 hord
  have hae := N4_5I.C3a k Word.bare hk good_fixed.1 hleg
  obtain ⟨T, hpos, hthin⟩ := tube_thin h11 he hk
  set S := {c : Curve | c.finish = pole ∧ T.follows (c.map f)} with hS
  set S' := {c : Curve | (c.finish = pole ∧ T.follows (c.map f)) ∧ c.Simple ∧
    c.trace ⊆ closure half} with hS'
  have hSS' : 0 < μ S' := by
    refine hpos.trans_le (measure_mono_ae ?_)
    filter_upwards [hae] with c hc
    exact fun hcS => ⟨hcS, hc.1, hc.2.2.2.1⟩
  have hmapf : AEMeasurable (fun c : Curve => c.map f) μ :=
    N17_2Chart.aemeasurable_map isClosed_closure.isCompact fix_cont
      (hae.mono fun c hc => hc.2.2.2.1)
  set Φ : Curve → Curve := fun c =>
    (((c.map f).through (cupData η ∅).box.v).rev).through (cupData η ∅).box.w with hΦ
  have hrev : Measurable fun c : Curve => c.rev := N17_2Rev.continuous_rev.measurable
  have hΦm : AEMeasurable Φ (μ.restrict S') :=
    (((meas_thr hw).comp (hrev.comp (meas_thr hv))).comp_aemeasurable hmapf).restrict
  have hmem : ∀ c ∈ S', (c.map f).through (cupData η ∅).box.v =
        ((c.map f).through (cupData η ∅).box.v).through (cupData η ∅).box.v ∧
      ((c.map f).through (cupData η ∅).box.v).finish ∈ (cupData η ∅).box.v ∧ Φ c ∈ crossSet η ∧
      (cupData η ∅).small.follows
        (((c.map f).through (cupData η ∅).box.v).rev.after (Φ c)) := by
    intro c hc
    obtain ⟨G, hG⟩ := hthin c hc.2.1 hc.2.2 hc.1.1 hc.1.2
    exact thin_rear he ∅ hG
  set ν := (μ.restrict S').map Φ with hν
  have hνpos : 0 < ν (crossSet η) := by
    refine hSS'.trans_le ?_
    refine le_trans ?_ (Measure.le_map_apply hΦm _)
    refine le_trans (le_of_eq (Measure.restrict_apply_self μ S').symm) (measure_mono ?_)
    exact fun c hc => (hmem c hc).2.2.1
  obtain ⟨K, hKsub, hKc, hKpos⟩ := (meas_crossSet he).exists_lt_isCompact_of_ne_top
    (μ := ν) (measure_ne_top ν _) hνpos
  have hcomp : compactCurves K := by
    refine ⟨hKc.measurableSet, fun g hg => ?_⟩
    obtain ⟨c, hc, u, hu, h⟩ := hKc.isSeqCompact hg
    exact ⟨c, hc, u, hu, (CurveMeas.directedLimit_iff _ _).2 h⟩
  refine ⟨K, hcomp, fun c hc => crossSet_across he K (hKsub hc), ?_⟩
  set F := cupData η K with hF
  have hseg : Measurable F.segment := (meas_thr hw).comp hrev
  have e1 : F.base k univ =
      ((F.fixed.law k).map fun c => c.through F.box.v) {c | F.rear c} := by
    show ((((F.fixed.law k).map fun c => c.through F.box.v).restrict {c | F.rear c}).map
      F.segment) univ = _
    rw [Measure.map_apply hseg MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  have e2 : F.fixed.law k = μ.map fun c => c.map f := rfl
  rw [e1, e2]
  have h3 : 0 < μ (Φ ⁻¹' K ∩ S') := by
    have h4 : ν K = μ (Φ ⁻¹' K ∩ S') := by
      rw [hν, Measure.map_apply_of_aemeasurable hΦm hKc.measurableSet,
        Measure.restrict_apply₀ (hΦm.nullMeasurableSet_preimage hKc.measurableSet)]
    rw [← h4]
    exact hKpos
  refine h3.trans_le ?_
  refine le_trans ?_ (Measure.le_map_apply (meas_thr hv).aemeasurable _)
  have h5 : AEMeasurable (fun c : Curve => c.map f) μ := hmapf
  refine le_trans (measure_mono ?_) (Measure.le_map_apply h5 _)
  rintro c ⟨hcK, hcS⟩
  obtain ⟨m1, m2, -, m4⟩ := hmem c hcS
  exact ⟨m1, m2, hcK, m4⟩

end IGBlueprint.Lib.N11_4
