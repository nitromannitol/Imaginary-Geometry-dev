import IGBlueprint.Lib.N76_5Core
import IGBlueprint.Lib.N76_5Field
import IGBlueprint.Lib.N76_5SeamNull

/-! `TailAgreement` of 76.5, from the readings of the disk law. The seam premises are
`coneSeamPremise` of `N76_5SeamNull`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N76_5Tail

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.N765
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- The strip chart of a bead in the plane: conformal, onto the disc of the bead. -/
theorem strip_conformal {D : BeadSequence} {A : Curve} (M : Maps D A) (n : ℕ) :
    DifferentiableOn ℂ (localCoord (D n).2.strip) stripArea ∧
      InjOn (localCoord (D n).2.strip) stripArea ∧
      (∀ z ∈ stripArea, (D n).2.strip (pt z) = pt (localCoord (D n).2.strip z)) ∧
      pt '' (localCoord (D n).2.strip '' stripArea) = (D n).2.openDisk := by
  have hS : IsOpen stripArea :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hH : ∀ z ∈ stripArea, Complex.exp z ∈ QuantumZipper.H := fun z hz => by
    show 0 < (Complex.exp z).im
    rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)
  have hv : ∀ z ∈ stripArea, (D n).2.strip (pt z) =
      N76_4Rigid.disc (M.F n) (pt (Complex.exp z)) := fun z hz => M.strip n z (subset_closure hz)
  have hpt : ∀ z ∈ stripArea, (D n).2.strip (pt z) = pt (localCoord (D n).2.strip z) :=
    fun z hz => by
      have e : localCoord (D n).2.strip z = Complex.exp (value (M.F n (pt (Complex.exp z)))) := by
        show value ((D n).2.strip (pt z)) = _
        rw [hv z hz]
        rfl
      rw [e, hv z hz]
      rfl
  have hhalf : ∀ z ∈ stripArea, pt (Complex.exp z) ∈ half := fun z hz =>
    mem_image_of_mem _ (hH z hz)
  refine ⟨?_, ?_, hpt, ?_⟩
  · refine ((M.holo n).comp Complex.differentiable_exp.differentiableOn hH).congr fun z hz => ?_
    show value ((D n).2.strip (pt z)) = _
    rw [hv z hz]
    rfl
  · intro a ha b hb e
    have h1 : (D n).2.strip (pt a) = (D n).2.strip (pt b) := by rw [hpt a ha, hpt b hb, e]
    rw [hv a ha, hv b hb] at h1
    have h2 := OnePoint.coe_injective (M.inj n (hhalf a ha) (hhalf b hb) h1)
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [ha.1, Real.pi_pos]) ha.2.le
      (by linarith [hb.1, Real.pi_pos]) hb.2.le h2
  · rw [← M.image n]
    ext q
    constructor
    · rintro ⟨-, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, hhalf z hz, by rw [← hv z hz, hpt z hz]⟩
    · rintro ⟨-, ⟨w, hw, rfl⟩, rfl⟩
      have hw' : 0 < w.im := hw
      have hw0 : w ≠ 0 := fun c => by simp [c] at hw'
      have hz : Complex.log w ∈ stripArea := by
        refine ⟨?_, ?_⟩
        · rw [Complex.log_im]
          exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hw'.le) fun c => by
            have := (Complex.arg_eq_zero_iff.1 c.symm).2
            exact hw'.ne' this
        · rw [Complex.log_im]
          exact lt_of_le_of_ne (Complex.arg_le_pi _) fun c => by
            have := (Complex.arg_eq_pi_iff.1 c).2
            exact hw'.ne' this
      refine ⟨_, mem_image_of_mem _ hz, ?_⟩
      rw [← hpt _ hz, hv _ hz, Complex.exp_log hw0]

/-- The field clause for a map which agrees with the strip charts of the matched beads. -/
theorem field_of_strip {γ lam : ℝ} {D D' : BeadSequence} {A A' : Curve} {h h' : PlaneField}
    (G : Good γ D A h) (G' : Good γ D' A' h') {n₀ n₀' : ℕ} {σ : ℕ → ℕ}
    (field : ∀ n, (D n₀).1 ≤ (D n).1 → (D' (σ n)).2.field =
      (D n).2.field + regular quantumStrip (fun _ => 2/γ*Real.log lam))
    {x₀ yL yR : ℝ} (hov : OverlapAt γ D n₀ x₀ yL yR) {f : SphereMap}
    (hf : IsUniformization f (connectedComponentIn (overlapLoop (D n₀).2 yL yR)ᶜ pole)
      (connectedComponentIn (overlapLoop (D' n₀').2 yL yR)ᶜ pole)) (hpole : f pole = pole)
    (hpV : pole ∈ connectedComponentIn (overlapLoop (D n₀).2 yL yR)ᶜ pole)
    (h0 : pt 0 ∉ connectedComponentIn (overlapLoop (D' n₀').2 yL yR)ᶜ pole)
    (hstrip : ∀ n, (D n₀).1 ≤ (D n).1 → ∀ z ∈ closure stripArea,
      (D n).2.strip (pt z) ∈ closure (connectedComponentIn (overlapLoop (D n₀).2 yL yR)ᶜ pole) →
        f ((D n).2.strip (pt z)) = (D' (σ n)).2.strip (pt z)) :
    FieldAgrees γ lam f (connectedComponentIn (overlapLoop (D n₀).2 yL yR)ᶜ pole) h h' := by
  set V := connectedComponentIn (overlapLoop (D n₀).2 yL yR)ᶜ pole with hVd
  obtain ⟨M⟩ := maps_exist G.chain
  obtain ⟨M'⟩ := maps_exist G'.chain
  have meet := meet_of_overlap G.chain M hov
  let S : Side₀ γ (D) A n₀ x₀ (ends yL yR) := ⟨G.chain, M, meet⟩
  have hV : V = S.side := by
    show connectedComponentIn (overlapLoop (D n₀).2 yL yR)ᶜ pole = _
    rw [overlapLoop_eq M]
    exact S.component_eq
  let I := {n // (D n₀).1 ≤ (D n).1}
  have c1 := fun i : I => strip_conformal M i.1
  have c2 := fun i : I => strip_conformal M' (σ i.1)
  refine field_agrees hf hpole hpV h0 G.null G.sob G'.sob
    (fun i : I => localCoord (D i.1).2.strip) (fun i : I => localCoord (D' (σ i.1)).2.strip)
    (fun i : I => (D i.1).2.field) (fun i => ⟨(c1 i).1, (c1 i).2.1⟩)
    (fun i => ⟨(c2 i).1, (c2 i).2.1⟩) (fun i => (G.res i.1).1.2) (fun i => ?_)
    (fun i z hz hzV => ?_) (fun i j => ?_) (fun w hw hwE => ?_)
  · have := (G'.res (σ i.1)).1.2
    rwa [field i.1 i.2] at this
  · have e1 := (c1 i).2.2.1 z hz
    have h1 := hstrip i.1 i.2 z (subset_closure hz) (e1 ▸ subset_closure hzV)
    rw [e1, (c2 i).2.2.1 z hz] at h1
    show value (f (pt (localCoord (D i.1).2.strip z))) = _
    rw [h1]
    rfl
  · have key : ∀ a b : I, ∀ w, w ∈ localCoord (D a.1).2.strip '' stripArea →
        w ∈ localCoord (D b.1).2.strip '' stripArea →
        localCoord (D a.1).2.strip '' stripArea ⊆
          localCoord (D b.1).2.strip '' stripArea := by
      intro a b w ha hb v hv
      have h1 : pt w ∈ (D a.1).2.openDisk := (c1 a).2.2.2 ▸ mem_image_of_mem _ ha
      have h2 : pt w ∈ (D b.1).2.openDisk := (c1 b).2.2.2 ▸ mem_image_of_mem _ hb
      have e : (D a.1).2.openDisk = (D b.1).2.openDisk := by
        obtain ⟨p, -, ep⟩ := M.comp a.1
        obtain ⟨q, -, eq⟩ := M.comp b.1
        rw [ep] at h1
        rw [eq] at h2
        rw [ep, eq, connectedComponentIn_eq h1, connectedComponentIn_eq h2]
      have h3 : pt v ∈ (D a.1).2.openDisk := (c1 a).2.2.2 ▸ mem_image_of_mem _ hv
      rw [e, ← (c1 b).2.2.2] at h3
      obtain ⟨v', hv', ev⟩ := h3
      rwa [← OnePoint.coe_injective ev]
    by_cases h : Disjoint (localCoord (D i.1).2.strip '' stripArea)
        (localCoord (D j.1).2.strip '' stripArea)
    · exact Or.inr h
    obtain ⟨w, hi, hj⟩ := not_disjoint_iff.1 h
    exact Or.inl (Subset.antisymm (key i j w hi hj) (key j i w hj hi))
  · change pt w ∈ V at hw
    rw [hV] at hw
    rcases hw with ⟨τ, hτ, e⟩ | hw
    · exact absurd ⟨τ, ⟨(S.t_mem.1.trans hτ.1).le, hτ.2⟩, e⟩ hwE
    obtain ⟨n, hn, hw⟩ := mem_iUnion₂.1 hw
    have h1 := famI_image (n₀ := n₀) (xs := ends yL yR) M n hw
    rw [← (c1 ⟨n, hn⟩).2.2.2] at h1
    obtain ⟨v, hv, ev⟩ := h1
    exact ⟨⟨n, hn⟩, OnePoint.coe_injective ev ▸ hv⟩

/-- **76.5, `TailAgreement`**, with the readings of the disk law as premise. -/
theorem tailAgreement_of (γ W : ℝ) (hγ : γ ∈ Ioo (0:ℝ) 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (hd : DiskReadings γ W)
    (P : Measure (C(ℝ, ℝ) × PlaneField)) (hP : thinCone γ W P)
    (D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence)
    (hD : AEMeasurable D ((zipperOrientedLaw γ W).prod P))
    (hweld : ∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, weldedSeam γ (D x) x.1)
    (hres : ∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, ∀ n, ((D x n).2).resolve γ x.1 x.2.2)
    (hwedge : quantumWedge γ W (((zipperOrientedLaw γ W).prod P).map D)) :
    ∃ G : Set (Curve × C(ℝ, ℝ) × PlaneField),
      (∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, x ∈ G) ∧
      ∀ x ∈ G, ∀ x' ∈ G, ∀ lam : ℝ, 0 < lam → ∀ (n₀ n₀' : ℕ) (σ : ℕ → ℕ),
        BijOn σ {n | (D x n₀).1 ≤ (D x n).1} {n | (D x' n₀').1 ≤ (D x' n).1} → σ n₀ = n₀' →
        (∀ n k, (D x n₀).1 ≤ (D x n).1 → (D x n).1 < (D x k).1 →
          (D x' (σ n)).1 < (D x' (σ k)).1) →
        (∀ n, (D x n₀).1 ≤ (D x n).1 → (D x' (σ n)).2.field =
          (D x n).2.field + regular quantumStrip (fun _ => 2/γ*Real.log lam)) →
        (let a := beadTotals γ (D x) (Ioo 0 (D x n₀).1)
         let a' := beadTotals γ (D x') (Ioo 0 (D x' n₀').1)
         a'.1 - a'.2 = lam*(a.1 - a.2)) →
        ∀ x₀ yL yR : ℝ, OverlapAt γ (D x) n₀ x₀ yL yR →
          let V := connectedComponentIn (overlapLoop (D x n₀).2 yL yR)ᶜ pole
          let V' := connectedComponentIn (overlapLoop (D x' n₀').2 yL yR)ᶜ pole
          ∃ f : SphereMap, IsUniformization f V V' ∧ f pole = pole ∧
            (∀ n, (D x n₀).1 ≤ (D x n).1 → ∀ z ∈ closure stripArea,
              (D x n).2.strip (pt z) ∈ closure V →
                f ((D x n).2.strip (pt z)) = (D x' (σ n)).2.strip (pt z)) ∧
            FieldAgrees γ lam f V x.2.2 x'.2.2 := by
  have hS : ConeSeamPremise γ W := coneSeamPremise γ W hγ hW
  refine ⟨{x | Good γ (D x) x.1 x.2.2},
    ae_good hγ hW hP hD hweld hres hwedge hS hd, ?_⟩
  intro x hx x' hx' lam hlam n₀ n₀' σ bij base mono field hbeads x₀ yL yR hov V V'
  have G : Good γ (D x) x.1 x.2.2 := hx
  have G' : Good γ (D x') x'.1 x'.2.2 := hx'
  obtain ⟨f, hf, hpole, hpV, h0, hstrip, -⟩ :=
    core hγ.1.ne' G G' hlam bij base mono field hbeads hov
  exact ⟨f, hf, hpole, hstrip, field_of_strip G G' field hov hf hpole hpV h0 hstrip⟩

/-- **The chart between two samples with matched beads**: its uniformization, field and seam
clauses together. -/
theorem far_chart {γ : ℝ} (hγ : γ ≠ 0) {D D' : BeadSequence} {A A' : Curve} {h h' : PlaneField}
    (G : Good γ D A h) (G' : Good γ D' A' h') {lam : ℝ} (hlam : 0 < lam) {n₀ n₀' : ℕ} {σ : ℕ → ℕ}
    (bij : BijOn σ {n | (D n₀).1 ≤ (D n).1} {n | (D' n₀').1 ≤ (D' n).1}) (base : σ n₀ = n₀')
    (mono : ∀ n k, (D n₀).1 ≤ (D n).1 → (D n).1 < (D k).1 → (D' (σ n)).1 < (D' (σ k)).1)
    (field : ∀ n, (D n₀).1 ≤ (D n).1 → (D' (σ n)).2.field =
      (D n).2.field + regular quantumStrip (fun _ => 2/γ*Real.log lam))
    (hbeads : (beadTotals γ D' (Ioo 0 (D' n₀').1)).1 - (beadTotals γ D' (Ioo 0 (D' n₀').1)).2 =
      lam * ((beadTotals γ D (Ioo 0 (D n₀).1)).1 - (beadTotals γ D (Ioo 0 (D n₀).1)).2))
    {x₀ yL yR : ℝ} (hov : OverlapAt γ D n₀ x₀ yL yR) :
    ∃ f : SphereMap,
      IsUniformization f (connectedComponentIn (overlapLoop (D n₀).2 yL yR)ᶜ pole)
        (connectedComponentIn (overlapLoop (D' n₀').2 yL yR)ᶜ pole) ∧ f pole = pole ∧
      pole ∈ connectedComponentIn (overlapLoop (D n₀).2 yL yR)ᶜ pole ∧
      pt 0 ∉ connectedComponentIn (overlapLoop (D' n₀').2 yL yR)ᶜ pole ∧
      FieldAgrees γ lam f (connectedComponentIn (overlapLoop (D n₀).2 yL yR)ᶜ pole) h h' ∧
      (∀ τ ∈ Ico (0:ℝ) 1, x₀ ≤ clk γ D τ → ∃ τ' ∈ Ico (0:ℝ) 1,
        clk γ D' τ' = lam * clk γ D τ + ((beadTotals γ D' (Ioo 0 (D' n₀').1)).1 -
          lam * (beadTotals γ D (Ioo 0 (D n₀).1)).1) ∧ f (A.run τ) = A'.run τ') := by
  obtain ⟨f, hf, hpole, hpV, h0, hstrip, hrun⟩ :=
    core hγ G G' hlam bij base mono field hbeads hov
  exact ⟨f, hf, hpole, hpV, h0, field_of_strip G G' field hov hf hpole hpV h0 hstrip, hrun⟩

/-- The statement `TailAgreement`, from the readings of the disk law. -/
theorem tailAgreement_frozen
    (hd : ∀ γ W : ℝ, γ ∈ Ioo (0:ℝ) 2 → W ∈ Ioo 0 (γ^2/2) → DiskReadings γ W) :
    IGBlueprint.N765.TailAgreement :=
  fun γ W hγ hW P hP D hD hweld hres hwedge =>
    tailAgreement_of γ W hγ hW (hd γ W hγ hW) P hP D hD hweld hres hwedge

end IGBlueprint.Lib.N76_5Tail
