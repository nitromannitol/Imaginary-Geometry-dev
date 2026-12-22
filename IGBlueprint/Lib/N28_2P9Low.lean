import IGBlueprint.Lib.N28_2P9LowPast
import IGBlueprint.Lib.N28_2P9LowGeo
import IGBlueprint.Lib.N28_2P9LowReal

/-!
# Node 28.2, piece P9c: the field behind the contact for a gap in `(-πχ, 0]`

`ChartAt`: what the measurable first-contact chart says about one sample. `chart_at`: it holds almost surely, for each of
the two lines. `contact_room`: a contact of the passages is the first contact of the paths, and the room behind it.
`exists_low`: the field behind the contact is a flat field, independent of the past.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P9Low

open IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N28_2P7 IGBlueprint.Lib.N28_2P9
open InteractingSLE InteractingSLE.Restart InteractingSLE.Supp9B
open QuantumZipper (Hbar)

/-- The chart `ψ` at the first contact of the paths `Γ` and `Δ`, with the continuation `A` of `Γ`. -/
def ChartAt (ψ : ℂ → ℂ) (Γ Δ : ℝ≥0 → ℂ) (ζ ξ : ℝ≥0∞) (A : Curve) (E : Prop) : Prop :=
  (HasContact Γ ζ Δ ξ → ∃ s₀ t₀, IsFirstContact Γ ζ Δ ξ s₀ t₀) ∧
  ∀ s₀ t₀, IsFirstContact Γ ζ Δ ξ s₀ t₀ → (s₀ : ℝ≥0∞) < ζ → (t₀ : ℝ≥0∞) < ξ → E ∧
    Outer ψ (Γ '' Icc 0 s₀ ∪ Δ '' Icc 0 t₀) ∧ ψ 0 = Γ s₀ ∧
    ∃ (γ : ℝ≥0 → ℂ) (U : ℝ≥0∞) (c : ℝ≥0 → ℝ≥0), ContinuousOn γ {u | (u : ℝ≥0∞) ≤ U} ∧
      StrictMonoOn c {u | (u : ℝ≥0∞) ≤ U} ∧ c '' {u | (u : ℝ≥0∞) ≤ U} = {s | s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ ζ} ∧
      (∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ U → γ u ∈ Hbar) ∧ (∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ U → Γ (c u) = ψ (γ u)) ∧
      A = completedTrace γ U

theorem first_symm {Γ Δ : ℝ≥0 → ℂ} {ζ ξ : ℝ≥0∞} {s₀ t₀ : ℝ≥0} (h : IsFirstContact Γ ζ Δ ξ s₀ t₀) :
    IsFirstContact Δ ξ Γ ζ t₀ s₀ :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun t s ht hs hst => (h.2.2.2 s t hs ht hst.symm).symm⟩

/-- **The chart facts for one sample, for both lines.** -/
theorem chart_at {Ω : Type} [MeasurableSpace Ω] {d : PairData Ω} (hd : d.IsMeasGood) {ω : Ω}
    {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} (e1 : d.ζ₁ ω = ζ₁) (e2 : d.ζ₂ ω = ζ₂)
    (hG : ω ∈ d.G) (a1 : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ → d.η₁ ω s = η₁ s)
    (a2 : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ₂ → d.η₂ ω t = η₂ t) {γ₁ γ₂ : ℝ≥0 → ℂ} {U₁ U₂ : ℝ≥0∞}
    (c1 : ContinuousOn γ₁ {u | (u : ℝ≥0∞) ≤ U₁}) (c2 : ContinuousOn γ₂ {u | (u : ℝ≥0∞) ≤ U₂})
    (hclock : ∀ s₀ t₀ : ℝ≥0, IsFirstContact η₁ ζ₁ η₂ ζ₂ s₀ t₀ → (s₀ : ℝ≥0∞) < ζ₁ → (t₀ : ℝ≥0∞) < ζ₂ →
      ω ∈ meetSet d ∧ IsChartClockData (d.inv ω) η₁ ζ₁ s₀ η₂ ζ₂ t₀ γ₁ γ₂ U₁ U₂) :
    ChartAt (d.inv ω) η₁ η₂ ζ₁ ζ₂ (completedTrace γ₁ U₁) (ω ∈ meetSet d) ∧
      ChartAt (d.inv ω) η₂ η₁ ζ₂ ζ₁ (completedTrace γ₂ U₂) (ω ∈ meetSet d) := by
  have hE : HasContact η₁ ζ₁ η₂ ζ₂ → ω ∈ d.E ∧ IsFirstContact η₁ ζ₁ η₂ ζ₂ (d.s₀ ω) (d.t₀ ω) := fun h => by
    have h1 : ω ∈ d.E := ⟨hG, by
      show HasContact (d.η₁ ω) (d.ζ₁ ω) (d.η₂ ω) (d.ζ₂ ω)
      rw [e1, e2]; exact (hasContact_congr a1 a2).2 h⟩
    have h2 := hd.isFirstContact h1
    rw [e1, e2] at h2
    exact ⟨h1, (isFirstContact_congr a1 a2).1 h2⟩
  have key : ∀ s₀ t₀ : ℝ≥0, IsFirstContact η₁ ζ₁ η₂ ζ₂ s₀ t₀ →
      Outer (d.inv ω) (η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀) ∧ d.inv ω 0 = η₁ s₀ := fun s₀ t₀ h => by
    obtain ⟨h1, h2⟩ := hE ⟨s₀, t₀, h.1, h.2.1, h.2.2.1⟩
    have h3 := h2.2.2.2 s₀ t₀ h.1 h.2.1 h.2.2.1
    have h4 := h.2.2.2 _ _ h2.1 h2.2.1 h2.2.2.1
    have hs : d.s₀ ω = s₀ := le_antisymm h3.1 h4.1
    have ht : d.t₀ ω = t₀ := le_antisymm h3.2 h4.2
    have hO := contact_outer' hd h1
    obtain ⟨-, hC⟩ := hd.isFirstContactChart h1
    have hz : d.inv ω 0 = d.η₁ ω (d.s₀ ω) := hC.2.2.2.2.2.2.2.2.1
    rw [PairData.K_of_mem h1, hs, ht] at hO
    rw [hs, a1 s₀ h.1] at hz
    have hK : prefixSet (d.η₁ ω) s₀ (d.η₂ ω) t₀ = η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀ := by
      show _ '' _ ∪ _ '' _ = _
      rw [image_Icc_congr a1 h.1, image_Icc_congr a2 h.2.1]
    rw [hK] at hO
    exact ⟨hO, hz⟩
  refine ⟨⟨fun h => ⟨_, _, (hE h).2⟩, fun s₀ t₀ h hs ht => ?_⟩, ⟨fun ⟨s, t, hs, ht, hst⟩ => ?_, fun t₀ s₀ h ht hs => ?_⟩⟩
  · obtain ⟨hm, c, c', g1, g2, g3, g4, g5, g6, g7, g8⟩ := hclock s₀ t₀ h hs ht
    exact ⟨hm, (key s₀ t₀ h).1, (key s₀ t₀ h).2, γ₁, U₁, c, c1, g1, g2, g5, g7, rfl⟩
  · exact ⟨_, _, first_symm (hE ⟨t, s, ht, hs, hst.symm⟩).2⟩
  · have h' := first_symm h
    obtain ⟨hm, c, c', g1, g2, g3, g4, g5, g6, g7, g8⟩ := hclock s₀ t₀ h' hs ht
    exact ⟨hm, by rw [union_comm]; exact (key s₀ t₀ h').1, (key s₀ t₀ h').2.trans h'.2.2.1, γ₂, U₂, c', c2, g3, g4, g6,
      g8, rfl⟩

/-- **A contact of the passages and the room behind it.** -/
theorem contact_room {e : Side} {a b : Passage} {Γ Δ : ℝ≥0 → ℂ} {ζ ξ : ℝ≥0∞} {ρ ρ' : ℝ → ℝ≥0} {xa xb : ℝ}
    {ψ : ℂ → ℂ} {α : ℂ → ℝ} {A : Curve} {E : Prop} (hx : 0 < e.sign * (xb - xa)) (pa : Path a xa Γ ζ ρ)
    (pb : Path b xb Δ ξ ρ') (Γb : ∀ s : ℝ≥0, 0 < s → (s : ℝ≥0∞) < ζ → Btw e xa xb (Γ s))
    (Δb : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < ξ → Btw e xa xb (Δ t)) (hC : ChartAt ψ Γ Δ ζ ξ A E)
    (hP : E → Plate ψ α ∧ ∀ δ > 0, ∃ R : ℝ, ∀ w ∈ QuantumZipper.H, R < ‖w‖ → |α w| < δ)
    (hA : E → A ∈ Clear e ∧ ∀ x : ℝ, x ≠ 0 → realPt x ∉ A.trace) {t τ : ℝ} (h : Contact a b e t τ) :
    E ∧ Room (a.earlier 1 ∪ b.earlier τ) e b.pos a.pos τ t (ψ ∘ markCoord e A) := by
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨h.ht.1.le, h.ht.2⟩
  have hτ' : τ ∈ Ico (0 : ℝ) 1 := ⟨h.hτ.1.le, h.hτ.2⟩
  have hs1 := pa.ride.lt t ht'
  have ht1 := pb.ride.lt τ hτ'
  have hm : Γ (ρ t) = Δ (ρ' τ) := by rw [← pa.ride.pos t ht', ← pb.ride.pos τ hτ', h.meet]
  obtain ⟨s₀, t₀, hf⟩ := hC.1 ⟨_, _, hs1.le, ht1.le, hm⟩
  obtain ⟨l1, l2⟩ := hf.2.2.2 _ _ hs1.le ht1.le hm
  -- the contact is the first contact
  have hs0 : (s₀ : ℝ≥0∞) < ζ := (ENNReal.coe_le_coe.2 l1).trans_lt hs1
  have ht0 : (t₀ : ℝ≥0∞) < ξ := (ENNReal.coe_le_coe.2 l2).trans_lt ht1
  have hτt : ρ' τ = t₀ := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) l2
    obtain ⟨S, hS, hn⟩ := h.new
    obtain ⟨v, hv, hv'⟩ := pb.ride.surj t₀ ht0
    obtain ⟨s, hs, hs'⟩ := pa.ride.surj s₀ hs0
    have h1 : v < τ := (pb.ride.mono.lt_iff_lt hv hτ').1 (by rw [hv']; exact hlt)
    have h2 : s ≤ t := (pa.ride.mono.le_iff_le hs ht').1 (by rw [hs']; exact l1)
    refine hn v ⟨hv.1, h1⟩ s ⟨hs.1, h2.trans hS.1.le⟩ ?_
    rw [pa.ride.pos s hs, pb.ride.pos v hv, hs', hv']
    exact hf.2.2.1
  have hts : ρ t = s₀ := pa.good.1 hs1.le hs0.le (by rw [hm, hτt]; exact hf.2.2.1.symm)
  obtain ⟨hE, hO, hz, hc⟩ := hC.2 s₀ t₀ hf hs0 ht0
  have hcap : Cap e a b Γ Δ ζ ξ ρ ρ' xa xb ψ α s₀ t₀ A :=
    ⟨hx, pa, pb, Γb, Δb, hO, (hP hE).1, (hP hE).2, hz, hf, hs0, ht0, hc, (hA hE).1, (hA hE).2⟩
  exact ⟨hE, hcap.room h.ht h.hτ hts hτt⟩

/-- **One side**: from the chart at the first contact to the field behind the contact. -/
theorem low_side {k : ℝ} (hk : flowing k) {α β θ₁ θ₂ : ℝ} {e : Side} (hθ : (θ₂ - θ₁) * chi k = e.sign * ((α - β) * chi k))
    (h1 : -(π * chi k) < e.sign * (gateOf k 0 e.sign α β).height k)
    (h2 : e.sign * (gateOf k 0 e.sign α β).height k ≤ 0)
    [IsProbabilityMeasure (gateOf k 0 e.sign α β).steps.law]
    {Γ Δ : HField → ℝ≥0 → ℂ} {ζ ξ : HField → ℝ≥0∞}
    (hF : IsFlowLine k (gateOf k 0 e.sign α β).steps.value (gateOf k 0 e.sign α β).steps.changes 0 α
      (gateOf k 0 e.sign α β).steps.law id Γ ζ)
    (hG : IsFlowLine k (gateOf k 0 e.sign α β).steps.value (gateOf k 0 e.sign α β).steps.changes e.sign β
      (gateOf k 0 e.sign α β).steps.law id Δ ξ)
    {d : PairData HField} (hd : d.IsMeasGood) (mE : MeasurableSet (meetSet d)) {A : HField → Curve}
    (hC : ∀ᵐ h ∂(gateOf k 0 e.sign α β).steps.law, ChartAt (d.inv h) (Γ h) (Δ h) (ζ h) (ξ h) (A h) (h ∈ meetSet d))
    (hA : (gateOf k 0 e.sign α β).steps.law (meetSet d) ≠ 0 →
      PathOf k (wordA k e θ₁ θ₂) ((gateOf k 0 e.sign α β).steps.law[|meetSet d])
        (fun h => shift (hd.chartField k id h) (e.select θ₁ θ₂ * chi k)) A)
    (hR : ∃ (R : Type) (_ : MeasurableSpace R) (r : HField → R), AEMeasurable r (gateOf k 0 e.sign α β).steps.law ∧
      ((gateOf k 0 e.sign α β).steps.law (meetSet d) ≠ 0 →
        IndepFun r (hd.chartField k id) ((gateOf k 0 e.sign α β).steps.law[|meetSet d])) ∧
      ∃ F₀ : R → ℂ → ℂ, (∀ p : Curve → ℂ, Measurable p → (∀ c, p c ∈ QuantumZipper.H) →
          Measurable fun q : R × Curve => F₀ q.1 (p q.2)) ∧ (∀ v, ContinuousOn (F₀ v) QuantumZipper.H) ∧
        (∀ᵐ h ∂(gateOf k 0 e.sign α β).steps.law, (d.chart h).2.1 = F₀ (r h)) ∧
          ∃ b₀ : R → ℂ → ℝ, ∀ h, backArg d h = b₀ (r h)) :
    ∃ (l r c₀ : ℝ) (Z : Type) (_ : MeasurableSpace Z) (E : Set HField) (z : HField → Z) (f : Z → ℂ → ℂ)
      (γ : Z → ℂ → ℝ) (x : HField → HField), r - l = e.sign * (gateOf k 0 e.sign α β).height k ∧
      FreshField (gateOf k 0 e.sign α β).steps.law k l r c₀ id E z f γ x ∧
      ∀ᵐ h ∂(gateOf k 0 e.sign α β).steps.law,
        let a := (gateOf k 0 e.sign α β).first k h; let b := (gateOf k 0 e.sign α β).second k h
        ∀ t τ : ℝ, Contact a b e t τ → h ∈ E ∧ Room (a.earlier 1 ∪ b.earlier τ) e b.pos a.pos τ t (f (z h)) := by
  obtain ⟨R, mR, r, mr, hind, F₀, mF₀, -, eF, b₀, eb⟩ := hR
  have hs : (0 : ℝ) ≠ e.sign := (side_ne e).symm
  obtain ⟨hv, -, hfa, hfb⟩ := gateOf_valid (k := k) (α := α) (β := β) hs
  have hgap : (θ₂ - θ₁) * chi k = e.sign * (gateOf k 0 e.sign α β).height k := hθ
  obtain ⟨q1, q2⟩ := low_fresh hk e (by rw [hgap]; exact h1) hd mE hA mr hind mF₀ eF eb
  refine ⟨_, _, _, R × Curve, inferInstance, meetSet d, _, _, _, _, (low_gap hk e θ₁ θ₂).trans hgap, q1, ?_⟩
  have pa := ae_path hk hv (x := 0) (θ := α) (ready_of_free hk.1 hv hfa) hF
  have pb := ae_path hk hv (x := e.sign) (θ := β) (ready_of_free hk.1 hv hfb) hG
  filter_upwards [q2, pa, pb, ae_between hk h1 h2 hF hG, hC] with h g1 ⟨ρ, g2⟩ ⟨ρ', g3⟩ g4 g5
  intro a b t τ hc
  have hE : h ∈ meetSet d → h ∈ d.E := fun hω => (mem_meetSet_iff.1 hω).1
  obtain ⟨m1, m2⟩ := contact_room (xa := 0) (xb := e.sign) (α := backArg d h) (by rw [sub_zero, side_sq]; exact one_pos)
    g2 g3 g4.1 g4.2 g5 (fun hω => ⟨contact_plate hd (hE hω), fun δ hδ => contact_small hd (hE hω) hδ⟩)
    (fun hω => ⟨(g1 hω).1, (g1 hω).2.1⟩) hc
  refine ⟨m1, ?_⟩
  show Room _ e _ _ τ t (fun z => F₀ (r h) (fullCoord e (A h) z))
  rw [(g1 m1).2.2]
  exact m2

end IGBlueprint.Lib.N28_2P9Low

namespace IGBlueprint.Lib.N28_2P9
open N28_2P9Low

/-- LAW part 3: the field behind the contact for a gap in `(-πχ, 0]`. -/
theorem exists_low {k : ℝ} (hk : flowing k) {α β : ℝ} {e : Side}
    (h1 : -(π * chi k) < e.sign * (gateOf k 0 e.sign α β).height k)
    (h2 : e.sign * (gateOf k 0 e.sign α β).height k ≤ 0) :
    ∃ (l r c₀ : ℝ) (Z : Type) (_ : MeasurableSpace Z) (E : Set HField) (z : HField → Z) (f : Z → ℂ → ℂ)
      (γ : Z → ℂ → ℝ) (x : HField → HField), r - l = e.sign * (gateOf k 0 e.sign α β).height k ∧
      FreshField (gateOf k 0 e.sign α β).steps.law k l r c₀ id E z f γ x ∧
      ∀ᵐ h ∂(gateOf k 0 e.sign α β).steps.law,
        let a := (gateOf k 0 e.sign α β).first k h; let b := (gateOf k 0 e.sign α β).second k h
        ∀ t τ : ℝ, Contact a b e t τ → h ∈ E ∧ Room (a.earlier 1 ∪ b.earlier τ) e b.pos a.pos τ t (f (z h)) := by
  have hs : (0 : ℝ) ≠ e.sign := (N27_4Fin.side_ne e).symm
  have hχ : 0 < chi k := InteractingSLE.Sec4.chiC_pos hk.1 hk.2
  obtain ⟨hv, -, -, -⟩ := gateOf_valid (k := k) (α := α) (β := β) hs
  have hP := N27_4Fin.prob_steps hk hv
  have hgff := N27_4Fin.gff_law hv
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := 0) (θ := α) hgff
  obtain ⟨Δ, ξ, hG⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := e.sign) (θ := β) hgff
  have hval := fun u => value_far k α β e (u := u)
  have hh : (gateOf k 0 e.sign α β).height k = (α - β) * chi k := rfl
  have h1' := h1
  rw [hh] at h1'
  cases e
  · -- the second line comes from the left
    have e0 : Side.left.sign = -1 := rfl
    have hθ : α < β + π := by
      rw [e0] at h1'
      by_contra! h3
      nlinarith [mul_le_mul_of_nonneg_right h3 hχ.le]
    have hl : ∀ y < Side.left.sign, (gateOf k 0 Side.left.sign α β).steps.value y = -lam k - β * chi k := fun y hy => by
      rw [e0] at hy
      rcases hval y (by linarith) (by rw [e0]; exact hy.ne) (fun h => by rw [e0] at h; linarith [h.2])
        with ⟨-, h4⟩ | ⟨h3, -⟩
      · rw [h4, e0]; ring
      · rw [e0] at h3; linarith
    have hr : ∀ y > 0, (gateOf k 0 Side.left.sign α β).steps.value y = lam k - α * chi k := fun y hy => by
      rcases hval y hy.ne' (by rw [e0]; linarith) (fun h => by rw [e0] at h; linarith [h.1])
        with ⟨h3, -⟩ | ⟨-, h4⟩
      · rw [e0] at h3; linarith
      · rw [h4, e0]; ring
    have hx : Side.left.sign < 0 := by rw [e0]; norm_num
    obtain ⟨d, hd, γ₁, γ₂, U₁, U₂, e1, e2, hae, -, -, -, -, c1, c2, mE, hclock, hlaw⟩ :=
      N27_4Fin.exists_contact_pair hk.1 hk.2 hv hx hθ hl hr hgff hF hG
    refine low_side hk (θ₁ := α) (θ₂ := β) (by rw [e0]; ring) h1 h2 hF hG hd mE ?_ (fun h0 => (hlaw h0).1)
      (contact_past hk.1 hk.2 hv hx hθ hl hr hgff hF hG hd e1 e2 hae)
    filter_upwards [hae, hclock] with h g1 g2
    exact (chart_at hd (congrFun e1 h) (congrFun e2 h) g1.1 g1.2.1 g1.2.2 (c1 h) (c2 h) g2).1
  · -- the second line comes from the right
    have e0 : Side.right.sign = 1 := rfl
    have hθ : β < α + π := by
      rw [e0] at h1'
      by_contra! h3
      nlinarith [mul_le_mul_of_nonneg_right h3 hχ.le]
    have hl : ∀ y < 0, (gateOf k 0 Side.right.sign α β).steps.value y = -lam k - α * chi k := fun y hy => by
      rcases hval y hy.ne (by rw [e0]; linarith) (fun h => by rw [e0] at h; linarith [h.1])
        with ⟨h3, -⟩ | ⟨-, h4⟩
      · rw [e0] at h3; linarith
      · rw [h4, e0]; ring
    have hr : ∀ y > Side.right.sign, (gateOf k 0 Side.right.sign α β).steps.value y = lam k - β * chi k := fun y hy => by
      rw [e0] at hy
      rcases hval y (by linarith) (by rw [e0]; exact hy.ne') (fun h => by rw [e0] at h; linarith [h.2])
        with ⟨-, h4⟩ | ⟨h3, -⟩
      · rw [h4, e0]; ring
      · rw [e0] at h3; linarith
    have hx : 0 < Side.right.sign := by rw [e0]; norm_num
    obtain ⟨d, hd, γ₁, γ₂, U₁, U₂, e1, e2, hae, -, -, -, -, c1, c2, mE, hclock, hlaw⟩ :=
      N27_4Fin.exists_contact_pair hk.1 hk.2 hv hx hθ hl hr hgff hG hF
    refine low_side hk (θ₁ := β) (θ₂ := α) (by rw [e0]; ring) h1 h2 hF hG hd mE ?_ (fun h0 => (hlaw h0).2)
      (contact_past hk.1 hk.2 hv hx hθ hl hr hgff hG hF hd e1 e2 hae)
    filter_upwards [hae, hclock] with h g1 g2
    exact (chart_at hd (congrFun e1 h) (congrFun e2 h) g1.1 g1.2.1 g1.2.2 (c1 h) (c2 h) g2).2

end IGBlueprint.Lib.N28_2P9
