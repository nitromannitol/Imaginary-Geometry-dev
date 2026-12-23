import IGBlueprint.Lib.N28_2P9Bnk
import IGBlueprint.Lib.N28_2P9Lat
import IGBlueprint.Lib.N28_2P9Hig
import IGBlueprint.Lib.N28_2P9Enter
import IGBlueprint.Lib.N28_2P9Spot

/-!
# Node 28.2, piece P9: the boundary values decide at a first contact

`LowGoal`: the field behind a contact for a gap in `(-πχ, 0]`. `flat_ahead`: the boundary values of a field which is
independent of the past, in the chart ahead of a contact. `banked_gap`: one force `v > -2` gives a positive difference
of the boundary values. `gate_ahead_of`: `GateAhead` from `LowGoal`. The three cases are the gap at most `-πχ` (no
contact, `ae_late`), the gap in `(-πχ, 0]` (the boundary values exclude one force `v > -2`) and the positive gap (the
second line enters the room behind the contact, `ae_high`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P9

/-- The field behind the first contact of the two lines of a gate, for a gap in `(-πχ, 0]`, is a field with two constant
boundary values with the difference of the gap, independent of the past. -/
def LowGoal (k : ℝ) : Prop :=
  ∀ {α β : ℝ} {e : Side}, -(π * chi k) < e.sign * (gateOf k 0 e.sign α β).height k →
    e.sign * (gateOf k 0 e.sign α β).height k ≤ 0 →
    ∃ (l r c₀ : ℝ) (Z : Type) (_ : MeasurableSpace Z) (E : Set HField) (z : HField → Z) (f : Z → ℂ → ℂ)
      (γ : Z → ℂ → ℝ) (x : HField → HField), r - l = e.sign * (gateOf k 0 e.sign α β).height k ∧
      FreshField (gateOf k 0 e.sign α β).steps.law k l r c₀ id E z f γ x ∧
      ∀ᵐ h ∂(gateOf k 0 e.sign α β).steps.law,
        let a := (gateOf k 0 e.sign α β).first k h; let b := (gateOf k 0 e.sign α β).second k h
        ∀ t τ : ℝ, Contact a b e t τ → h ∈ E ∧ Room (a.earlier 1 ∪ b.earlier τ) e b.pos a.pos τ t (f (z h))

/-- A contact with a chart ahead is in the half-plane. -/
theorem contact_up {D W : Set ℂ} {u : ℂ} {N : Nest} {E : Side} {p q : ℝ → ℂ} {τ t : ℝ} {χ : ℂ → ℂ} (hN : N.valid)
    (hD : D ⊆ H) (hp : Tendsto p (𝓝[<] τ) (𝓝 (p τ))) (hA : Ahead D W u N E p τ χ q t) : p τ ∈ H := by
  obtain ⟨ε, hε, h1⟩ := outer_ball hN
  obtain ⟨x, hx, hx'⟩ := hA.back
  have h2 : Tendsto (fun r => (x r : ℂ)) (𝓝[<] τ) (𝓝[closure (points N.outer.inside)] 0) := by
    have h3 := tendsto_real hx
    refine tendsto_nhdsWithin_iff.2 ⟨h3, ?_⟩
    filter_upwards [h3.eventually (ball_mem_nhds _ hε)] with r hr using h1 _ hr (by simp)
  have h0 := h1 0 (mem_ball_self hε) (by simp)
  have h3 := ((hA.cont 0 h0).tendsto.comp h2).congr' (hx'.mono fun r hr => hr.2)
  rw [tendsto_nhds_unique hp h3]
  exact hD (hA.maps h0)

/-- The boundary values of a field which is independent of the past, in the chart ahead of a contact. -/
theorem flat_ahead {k l r : ℝ} (hk : flowing k) {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MeasurableSpace Y] {P : Measure Ω} [IsFiniteMeasure P] (ν : Measure Y) [IsProbabilityMeasure ν] {D : Y → Set ℂ}
    (hD : ∀ y, IsOpen (D y) ∧ D y ⊆ H) (hDm : MeasurableSet {q : Y × ℂ | q.2 ∈ D q.1}) {u : Y → ℂ} (hu : Measurable u)
    {N : Nest} (hN : N.valid) {c₀ : ℝ} {h : Ω → HField} {E : Set Ω} {z : Ω → Z} {f : Z → ℂ → ℂ} {a : Z → ℂ → ℝ}
    {x : Ω → HField} (hF : FreshField P k l r c₀ h E z f a x) :
    ∀ᵐ q ∂ν.prod (P.restrict E), ∀ (W : Set ℂ) (e : Side) (p b : ℝ → ℂ) (τ t : ℝ) (F : ℂ ≃ₜ ℂ) (σ : ℝ),
      Room W e p b τ t (f (z q.2)) → Spot W p b τ t F σ → ∀ (e' : Side) (χ : ℂ → ℂ) (ω : ℂ → ℝ),
        Ahead (D q.1) W (u q.1) N e' p τ χ b t → Lift H χ ω → ∃ c : ℝ,
          BankVal N .left (shift (coordField N.middle.inside χ ω (chi k) (h q.2)) c) l ∧
          BankVal N .right (shift (coordField N.middle.inside χ ω (chi k) (h q.2)) c) r := by
  have hprob := Bnk.prob_flat l r
  let T : Set (Y × Z) := {q | ContinuousOn (f q.2) H ∧ InjOn (f q.2) H}
  obtain ⟨G, hG, hGf⟩ := exists_joint (T := T) (g := fun t => f t.1.2) (fun t => t.2.1) fun w hw =>
    (hF.mf w hw).comp (measurable_snd.comp measurable_subtype_coe)
  have hy : Measurable fun q : T × ℂ => q.1.1.1 := by fun_prop
  have hHm : MeasurableSet {q : T × ℂ | q.2 ∈ H} := measurable_snd N28_2FinPer.isOpen_H.measurableSet
  have hVm : MeasurableSet {q : T × ℂ | q.2 ∈ H ∩ f q.1.1.2 ⁻¹' D q.1.1.1} := by
    have h1 : {q : T × ℂ | q.2 ∈ H ∩ f q.1.1.2 ⁻¹' D q.1.1.1} =
        {q : T × ℂ | q.2 ∈ H} ∩ (fun q : T × ℂ => (q.1.1.1, G q)) ⁻¹' {q : Y × ℂ | q.2 ∈ D q.1} := by
      ext q
      refine and_congr_right fun hq => ?_
      show f q.1.1.2 q.2 ∈ D q.1.1.1 ↔ G (q.1, q.2) ∈ D q.1.1.1
      rw [hGf q.1 q.2 hq]
    rw [h1]
    exact hHm.inter ((hy.prodMk hG) hDm)
  have hC : MeasurableSet {q : T × ℂ | q.2 ∈ H ∧ f q.1.1.2 q.2 = u q.1.1.1} := by
    have h1 : {q : T × ℂ | q.2 ∈ H ∧ f q.1.1.2 q.2 = u q.1.1.1} =
        {q : T × ℂ | q.2 ∈ H} ∩ {q : T × ℂ | G q = u q.1.1.1} := by
      ext q
      refine and_congr_right fun hq => ?_
      show f q.1.1.2 q.2 = u q.1.1.1 ↔ G (q.1, q.2) = u q.1.1.1
      rw [hGf q.1 q.2 hq]
    rw [h1]
    exact hHm.inter (measurableSet_eq_fun hG (hu.comp hy))
  have key := ae_of_law ν (P.restrict E) (flat l r) hF.mz hF.mx hF.law
    (ae_flat hk l r hN (ν.prod ((P.restrict E).map z)) (T := T) (V := fun t => H ∩ f t.1.2 ⁻¹' D t.1.1)
      (fun t => ⟨t.2.1.isOpen_inter_preimage N28_2FinPer.isOpen_H (hD t.1.1).1, inter_subset_left⟩) hVm hC
      fun t c c' h1 h2 => t.2.2 h1.1 h2.1 (h1.2.trans h2.2.symm))
  filter_upwards [key, Measure.quasiMeasurePreserving_snd.ae hF.lift, Measure.quasiMeasurePreserving_snd.ae hF.field]
    with q h1 h2 h3 W e p b τ t F σ hR hS e' χ ω hA hω
  obtain ⟨-, z₀, hz₀, hzu, B, -, hB⟩ := enter hR hS (hD q.1).1 (hD q.1).2 hN hA
  obtain ⟨β, hI, hc⟩ := hB _ ω h2 hω
  obtain ⟨c, hc⟩ := hc (chi k) c₀ (h q.2)
  have h4 := h1 ⟨hR.holo.continuousOn, hR.inj.mono subset_closure⟩ z₀ ⟨hz₀, hzu⟩ B β hI
  rw [h3, hc] at h4
  exact ⟨c, h4⟩

/-- One force `v > -2` gives a positive difference of the two boundary values. -/
theorem banked_gap {k : ℝ} (hk : flowing k) {N : Nest} (hN : N.valid) {E : Side} {χ : ℂ → ℂ} {ω : ℂ → ℝ} {O : Window}
    {h : Fld O} (hb : Banked k N E χ ω h) {l r c : ℝ}
    (hl : BankVal N .left (shift (coordField N.middle.inside χ ω (chi k) h) c) l)
    (hr : BankVal N .right (shift (coordField N.middle.inside χ ω (chi k) h) c) r) : 0 < r - l := by
  obtain ⟨v, d, hv, hb⟩ := hb
  have hlam : 0 < lam k := N4_3.lam_pos hk.1
  have h1 := hb .left
  have h2 := hb .right
  rw [N28_2P1.bankVal_shift hN] at h1 h2 hl hr
  have h3 := tendsto_nhds_unique h1 hl
  have h4 := tendsto_nhds_unique h2 hr
  rw [(N28_2P1.one_heights k v E .left (N28_2P1.sign_mem_ray .left)).2] at h3
  rw [(N28_2P1.one_heights k v E .right (N28_2P1.sign_mem_ray .right)).2] at h4
  have h5 : r - l = (2 + v) * lam k := by
    cases E <;> simp [Side.sign] at h3 h4 <;> linarith
  rw [h5]
  exact mul_pos (by linarith) hlam

/-- **At a first contact the boundary values decide**, from the field behind the contact for a gap in `(-πχ, 0]`. -/
theorem gate_ahead_of {k : ℝ} (hk : flowing k) (hL : LowGoal k) : GateAhead k := by
  intro α β e Y _ ν _ D hD hDm u hu N hN
  have hs : (0 : ℝ) ≠ e.sign := by cases e <;> norm_num [Side.sign]
  have hP : IsProbabilityMeasure (gateOf k 0 e.sign α β).steps.law := N42_1Fin.prob_law hk (gateOf_valid hs).1
  have hsp := Measure.quasiMeasurePreserving_snd (μ := ν) |>.ae (ae_spot hk α β e)
  rcases le_or_gt (e.sign * (gateOf k 0 e.sign α β).height k) (-(π * chi k)) with h1 | h1
  · filter_upwards [Measure.quasiMeasurePreserving_snd (μ := ν) |>.ae (ae_late hk h1), hsp] with q h2 h3 a b t ht τ hτ
      h4 h5 h6 E χ ω hA hω hb
    exact absurd ⟨ht, hτ, h4, h5, h6, contact_up hN (hD q.1).2 (h3.2 τ hτ) hA⟩ (h2 t τ)
  rcases lt_or_ge 0 (e.sign * (gateOf k 0 e.sign α β).height k) with h2 | h2
  · filter_upwards [Measure.quasiMeasurePreserving_snd (μ := ν) |>.ae (ae_high hk h2), hsp] with q h2 h7 a b t ht τ hτ
      h4 h5 h6 E χ ω hA hω hb
    have hC : Contact a b e t τ := ⟨ht, hτ, h4, h5, h6, contact_up hN (hD q.1).2 (h7.2 τ hτ) hA⟩
    obtain ⟨f, c, g1, g2, g3⟩ := h2 t τ hC
    obtain ⟨F, σ, g4⟩ := h7.1 t τ hC
    exact lands_of hτ g1 g2 g3 g4 (hD q.1).1 (hD q.1).2 hN hA
  · obtain ⟨l, r, c₀, Z, _, E₀, z, f, γ, x, hlr, hF, hS⟩ := hL h1 h2
    have h3 := flat_ahead hk ν hD hDm hu hN hF
    have h4 : ν.prod ((gateOf k 0 e.sign α β).steps.law.restrict E₀) =
        (ν.prod (gateOf k 0 e.sign α β).steps.law).restrict (univ ×ˢ E₀) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have h5 : NullMeasurableSet ((univ : Set Y) ×ˢ E₀) (ν.prod (gateOf k 0 e.sign α β).steps.law) := by
      rw [univ_prod]
      exact hF.me.preimage Measure.quasiMeasurePreserving_snd
    rw [h4, ae_restrict_iff'₀ h5] at h3
    filter_upwards [h3, hsp, Measure.quasiMeasurePreserving_snd (μ := ν) |>.ae hS] with q h3 h7 h8 a b t ht τ hτ
      g1 g2 g3 E χ ω hA hω hb
    have hC : Contact a b e t τ := ⟨ht, hτ, g1, g2, g3, contact_up hN (hD q.1).2 (h7.2 τ hτ) hA⟩
    obtain ⟨F, σ, g4⟩ := h7.1 t τ hC
    obtain ⟨g5, g6⟩ := h8 t τ hC
    obtain ⟨c, g7, g8⟩ := h3 ⟨mem_univ _, g5⟩ _ e _ _ τ t F σ g6 g4 E χ ω hA hω
    have g9 := banked_gap hk hN hb g7 g8
    linarith

end IGBlueprint.Lib.N28_2P9
