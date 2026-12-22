import IGBlueprint.Lib.N56_3FinDefs
import IGBlueprint.Lib.N52_1FinLawCell
import IGBlueprint.Lib.N52_1FinLawDim

/-!
# Node 56.3, step 3: small boxes give small cells

`rimCells`: the facts on the contacts of the gate pair in a box, read in the logarithmic plane, for either line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N56_3Fin

open IGBlueprint IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N52_1Fin
open IGBlueprint.Lib.N28_2Fin (Fol Co IsPath)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)

/-- **Step 3.** -/
theorem rimCells {k : ℝ} (hk : flowing k) : RimCells k := by
  intro a b la lb hB hD s t hst T hT hbox δ hδ
  have ha : ProperLine a.pos := ⟨la.2.1, la.2.2.1, la.2.2.2.1, la.2.2.2.2⟩
  have hb : ProperLine b.pos := ⟨lb.2.1, lb.2.2.1, lb.2.2.2.1, lb.2.2.2.2⟩
  -- a box on which the exponential map is injective
  obtain ⟨δ₁, hδ₁, n1⟩ := Metric.eventually_nhds_iff_ball.1
    (ha.cont.continuousAt.eventually_mem (ball_mem_nhds (a.pos s) one_pos))
  obtain ⟨δ₂, hδ₂, n2⟩ := Metric.eventually_nhds_iff_ball.1
    (hb.cont.continuousAt.eventually_mem (show ball (a.pos s) 1 ∈ 𝓝 (b.pos t) by rw [hst]; exact ball_mem_nhds _ one_pos))
  obtain ⟨g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, hord, hTg, hF, hgood, b1, b2, b3, b4, b5, b6, b7, b8, R₁, R₂, -⟩ :=
    hbox (min δ (min δ₁ δ₂)) (lt_min hδ (lt_min hδ₁ hδ₂))
  have m0 := min_le_left δ (min δ₁ δ₂)
  have m1 := (min_le_right δ (min δ₁ δ₂)).trans (min_le_left _ _)
  have m2 := (min_le_right δ (min δ₁ δ₂)).trans (min_le_right _ _)
  have na : ∀ r ∈ Ioo s₀ s₁, a.pos r ∈ ball (a.pos s) 1 := fun r hr => n1 r (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have nb : ∀ r ∈ Ioo t₀ t₁, b.pos r ∈ ball (a.pos s) 1 := fun r hr => n2 r (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  obtain ⟨hfine, hhe⟩ := hT g hTg
  have hhe' : g.height k = b.offset - a.offset := hhe
  have hsg : Side.sign .left * g.height k = a.offset - b.offset := by rw [hhe']; show -1 * _ = _; ring
  have G : GateRim k .left g H' := hfine .left hord (by rw [hsg]; exact hD)
  obtain ⟨G1, G2, G3, G4⟩ := G
  have hgd : gateDim k .left g = ENNReal.ofReal (oneSidedDimension k (a.offset - b.offset)) := by unfold gateDim; rw [hsg]
  rw [hgd] at G1 G2 G3 G4
  have hs : s ∈ Ioo s₀ s₁ := ⟨b2, b3⟩
  have ht : t ∈ Ioo t₀ t₁ := ⟨b6, b7⟩
  have hVo : IsOpen (points C.cap) := C.cap.isOpen
  have epa : ∀ r, (a.project 0).pos r = Complex.exp (a.pos r) := fun r => add_zero _
  have epb : ∀ r, (b.project 0).pos r = Complex.exp (b.pos r) := fun r => add_zero _
  -- contacts of the lines are gate contacts
  have hp : ∀ r ∈ Ioo s₀ s₁, ∀ r' ∈ Ioo t₀ t₁, a.pos r = b.pos r' →
      (τ r, σ r') ∈ (g.first k H').gateContacts (g.second k H') := fun r hr r' hr' h => by
    have hr1 := Ioo_subset_Ioc_self hr
    have hr2 := Ioo_subset_Ioc_self hr'
    refine ⟨R₁.arc hr1, R₂.arc hr2, hgood.2.2.2.1 (R₁.cap r hr1) (R₂.cap r' hr2) ?_⟩
    rw [R₁.pos r hr1, R₂.pos r' hr2, epa, epb, h]
  have hoo : 0 < Side.sign .left * g.height k := hord.2.2
  have hχ : 0 < chi k := chi_pos hk
  have hone : OneOrder (g.first k H') (g.second k H') := hF.order .left hord.2.1
    ((neg_neg_of_pos (mul_pos Real.pi_pos hχ)).trans_eq' (by ring) |>.trans hoo)
  have pv : IsPath (g.first k H') := hF.line₁.isPath
  have pw : IsPath (g.second k H') := hF.line₂.isPath
  -- no common pieces near a contact
  have hoff : ∀ r ∈ Ioo s₀ s₁, ∀ r' ∈ Ioo t₀ t₁, a.pos r = b.pos r' →
      (∃ᶠ u in 𝓝 r', b.pos u ∉ range a.pos) ∧ ∃ᶠ u in 𝓝 r, a.pos u ∉ range b.pos := fun r hr r' hr' h => by
    obtain ⟨N, hN, N', hN', hno⟩ := (hF.pos .left hord _ (hp r hr r' hr' h)).2.2
    have cτ : ContinuousAt τ r := R₁.cont.continuousAt (Icc_mem_nhds hr.1 hr.2)
    have cσ : ContinuousAt σ r' := R₂.cont.continuousAt (Icc_mem_nhds hr'.1 hr'.2)
    have hnoco : ∀ s' ∈ Ioo s₀ s₁ ∩ τ ⁻¹' N, ∀ t' ∈ Ioo t₀ t₁ ∩ σ ⁻¹' N', ¬ Co a.pos b.pos s' t' := by
      rintro s' ⟨hs1, hs2⟩ t' ⟨ht1, ht2⟩ hco
      have g1 := R₁.arc (Ioo_subset_Ioc_self hs1)
      have g2 := R₂.arc (Ioo_subset_Ioc_self ht1)
      have h1 : Co (C.map ∘ (g.first k H').pos) (C.map ∘ (g.second k H').pos) (τ s') (σ t') := by
        refine (R₁.co hs1).symm.trans (Co.trans ?_ (R₂.co ht1))
        have h2 := N29_12Fin.Co.exp hco
        have e1 : (a.project 0).pos = fun r => Complex.exp (a.pos r) := funext epa
        have e2 : (b.project 0).pos = fun r => Complex.exp (b.pos r) := funext epb
        rw [e1, e2]; exact h2
      have h2 := Co.unmap hVo hgood.2.2.2.1 (hF.line₁.cont.continuousAt (Ico_mem_nhds g1.1 g1.2.1))
        (hF.line₂.cont.continuousAt (Ico_mem_nhds g2.1 g2.2.1)) (R₁.cap _ (Ioo_subset_Ioc_self hs1))
        (R₂.cap _ (Ioo_subset_Ioc_self ht1)) h1
      exact hno _ hs2 _ ht2 ((N28_2Fin.sameOut_iff pv pw (by rw [hF.line₁.I]; exact ⟨g1.1, g1.2.1⟩)
        (by rw [hF.line₂.I]; exact ⟨g2.1, g2.2.1⟩)).2 h2)
    have nA : Ioo s₀ s₁ ∩ τ ⁻¹' N ∈ 𝓝 r := inter_mem (Ioo_mem_nhds hr.1 hr.2) (cτ hN)
    have nB : Ioo t₀ t₁ ∩ σ ⁻¹' N' ∈ 𝓝 r' := inter_mem (Ioo_mem_nhds hr'.1 hr'.2) (cσ hN')
    constructor
    · intro h0
      simp only [not_not] at h0
      obtain ⟨s', hs1, t', ht1, hco⟩ := run_of_range ha hb h
        (fun p q x y h1 h2 hpq => (contact_lt_raw ha hb hB h1 h2).2 hpq) h0 nA nB
      exact hnoco s' hs1 t' ht1 hco.symm
    · intro h0
      simp only [not_not] at h0
      obtain ⟨t', ht1, s', hs1, hco⟩ := run_of_range hb ha h.symm
        (fun p q x y h1 h2 hpq => (contact_lt_raw ha hb hB h1.symm h2.symm).1 hpq) h0 nB nA
      exact hnoco s' hs1 t' ht1 hco
  -- the first gate contact and the contacts close to it
  obtain ⟨q, hq, q1, q2, hmin⟩ := first_contact hF.line₁ hF.line₂ hord.1.2.1 hone (hp s hs t ht hst)
  obtain ⟨r, hr, e1⟩ := R₁.surj hs hq.1.1 q1
  obtain ⟨r', hr', e2⟩ := R₂.surj ht hq.2.1.1 q2
  obtain ⟨ε₁, hε₁, g1⟩ := mono_surj R₁.cont R₁.mono ⟨hr.1, hr.2.trans_lt b3⟩
  obtain ⟨ε₂, hε₂, g2⟩ := mono_surj R₂.cont R₂.mono ⟨hr'.1, hr'.2.trans_lt b7⟩
  have back : ∀ p' ∈ Near ((g.first k H').gateContacts (g.second k H')) q (min ε₁ ε₂),
      ∃ u ∈ Ioo s₀ s₁, ∃ u' ∈ Ioo t₀ t₁, a.pos u = b.pos u' ∧ p' = (τ u, σ u') := by
    rintro p' ⟨hp', d1, d2⟩
    obtain ⟨u, hu, eu⟩ := g1 p'.1 (by rw [e1]; exact d1.trans_le (min_le_left _ _))
    obtain ⟨u', hu', eu'⟩ := g2 p'.2 (by rw [e2]; exact d2.trans_le (min_le_right _ _))
    refine ⟨u, hu, u', hu', N29_1.exp_injOn_ball _ (na u hu) (nb u' hu') ?_, Prod.ext eu.symm eu'.symm⟩
    rw [← epa, ← epb, ← R₁.pos u (Ioo_subset_Ioc_self hu), ← R₂.pos u' (Ioo_subset_Ioc_self hu'), eu, eu']
    exact congrArg C.map hp'.2.2
  constructor
  · refine ⟨(g.first k H').pos, (g.second k H').pos, (g.first k H').gateContacts (g.second k H'), points C.cap, C.map, s₀, s₁,
      t₀, t₁, τ, σ, ⟨hVo, hgood.2.2.1, hgood.2.2.2.1, by linarith, b2, b3, by linarith, by linarith, b6, b7, by linarith, R₁.cont,
        R₁.mono, R₂.cont, R₂.mono, fun r hr => ⟨R₁.cap r hr, (R₁.pos r hr).trans (epa r)⟩,
        fun r hr => ⟨R₂.cap r hr, (R₂.pos r hr).trans (epb r)⟩, hp, fun p hp => hp.2.2,
        fun r hr r' hr' h => (hoff r hr r' hr' h).1, ?_, ?_⟩⟩
    · rintro r hr r' hr' h ⟨u, hu, u', hu', h', hlt⟩
      exact G1 _ (hp r hr r' hr' h) ⟨_, hp u hu u' hu' h',
        R₁.mono (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hr) hlt⟩
    · intro D' hD'
      obtain ⟨p', hp', h1⟩ := G3 q hq hmin D' hD' _ (lt_min hε₁ hε₂)
      obtain ⟨u, hu, u', hu', h, rfl⟩ := back p' hp'
      exact ⟨u, hu, u', hu', h, h1⟩
  · refine ⟨(g.second k H').pos, (g.first k H').pos, Prod.swap '' (g.first k H').gateContacts (g.second k H'), points C.cap, C.map,
      t₀, t₁, s₀, s₁, σ, τ, ⟨hVo, hgood.2.2.1, hgood.2.2.2.1, by linarith, b6, b7, by linarith, by linarith, b2, b3, by linarith,
        R₂.cont, R₂.mono, R₁.cont, R₁.mono, fun r hr => ⟨R₂.cap r hr, (R₂.pos r hr).trans (epb r)⟩,
        fun r hr => ⟨R₁.cap r hr, (R₁.pos r hr).trans (epa r)⟩,
        fun r hr r' hr' h => ⟨_, hp r' hr' r hr h.symm, rfl⟩, ?_,
        fun r hr r' hr' h => (hoff r' hr' r hr h.symm).2, ?_, ?_⟩⟩
    · rintro _ ⟨p, hp, rfl⟩; exact hp.2.2.symm
    · rintro r hr r' hr' h ⟨u, hu, u', hu', h', hlt⟩
      exact G2 _ (hp r' hr' r hr h.symm) ⟨_, hp u' hu' u hu h'.symm,
        R₁.mono (Ioo_subset_Icc_self hu') (Ioo_subset_Icc_self hr') ((contact_lt_raw ha hb hB h'.symm h.symm).2 hlt)⟩
    · intro D' hD'
      obtain ⟨p', hp', h1⟩ := G4 q hq hmin D' hD' _ (lt_min hε₁ hε₂)
      obtain ⟨u, hu, u', hu', h, rfl⟩ := back p' hp'
      exact ⟨u', hu', u, hu, h.symm, h1⟩

end IGBlueprint.Lib.N56_3Fin
