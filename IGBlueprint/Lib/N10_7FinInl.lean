import IGBlueprint.Lib.N10_7FinSts
import IGBlueprint.Lib.N10_7FinInP
import IGBlueprint.Lib.N10_7FinVis

/-!
# Node 10.7: the coupling of a complete piece toward the tested end

`in_leg`: a complete piece with an admissible scale is cut while it is high, and its rest is a sample of the
chordal law with one mark on each side at the two gaps of the cut, given the past and the cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.StrongMarkov (rpathAt cutM)
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The stop of the piece `m` at its first admissible scale. -/
def stp (p : Pass) (Φ : SphereMap) (R r ε : ℝ) (j m : ℕ) : PrefixStop :=
  gst (bsel p.side R r (Φ ∘ (p.cursor m).chart) (p.cursor m).w) ε R j

/-- The piece has a high cut, and the sample is its rest. -/
def InGood (p : Pass) (Φ : SphereMap) (R r r₁ ε : ℝ) (j m : ℕ) (c : Curve) : Prop :=
  stg p m ∈ ES (stp p Φ R r ε j m) ∧ c = rpathAt W0 (Tm (stp p Φ R r ε j m)) (stg p m) ∧
    ∀ q ∈ (cutM (stp p Φ R r ε j m) (stg p m)).trace, Φ ((p.cursor m).chart q) ∉ lowC r₁

/-- The cut lies in the ball of `R` times the scale. -/
theorem cut_low {b ε R : ℝ} {j : ℕ} (hb : 0 < b) {a : Stage} (ha : a ∈ ES (gst b ε R j)) :
    (cutM (gst b ε R j) a).trace ⊆ lowC (R * b) := by
  obtain ⟨h1, h2, h3, -⟩ := ES_spec (gst_valid b ε R j) ha
  obtain ⟨-, h4, -⟩ := gst_cut hb ha
  intro q hq
  have h5 := h4.2.2
  rw [cutM_eq ha.1] at hq
  have h6 := hq
  rw [← h3, mem_seg (Gd.gst ha.1).1] at h6
  obtain ⟨u, -, rfl⟩ := h6
  exact mem_lowC.2 (mem_ball_zero_iff.1 (h5 hq)).le

theorem cut_sub {S : PrefixStop} (hS : S.Valid) : ∀ c ∈ S.hits, (S.cut c).trace ⊆ c.trace := by
  intro c hc
  obtain ⟨t, ht, h⟩ := (hS.2.2 c hc).1
  rw [← h]
  exact N6_4Fin.trace_part_sub le_rfl ht.1 ht.2

theorem marks_le {w : Word} {b : ℝ} (hb : 0 ≤ b) (h : ∀ σ, ∀ x ∈ w.sites σ, |x| ≤ b) :
    ∀ x ∈ w.marks, |x| ≤ b := by
  intro x hx
  rcases N6_4Fin.mem_marks.1 hx with rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · rw [abs_zero]; exact hb
  · exact h .left _ ⟨p.2, hp⟩
  · exact h .right _ ⟨p.2, hp⟩

/-- **A complete piece toward the tested end.** -/
theorem in_leg {k : ℝ} (hk : ordinary k) {B : ℝ} (hB : 0 ≤ B) {G : Set (List ℝ)} (hG : G.Finite)
    {a₁ a₂ : ℝ} (h1 : -2 < a₁) (h2 : -2 < a₂) :
    ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ {Ω X₀ Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X₀]
      [MeasurableSpace Z] [StandardBorelSpace Z] {P : Measure Ω} [IsProbabilityMeasure P] {s : Side} {N₀ : ℕ}
      {prior : Ω → X₀} {F : Ω → Pass} {e : X₀ → Z} {φ : Z → BankMap}, Fam k s B G N₀ P prior F e φ →
      ∀ {r L : ℝ}, 0 < r → 0 ≤ L → ∀ m ≤ N₀,
      (∀ᵐ ω ∂P, Act (F ω) m → ((F ω).cursor m).w.total .left = a₁ ∧ ((F ω).cursor m).w.total .right = a₂) →
      ∀ {sel : Ob X₀ → ℕ} {A : Set (Ob X₀)}, Measurable sel → MeasurableSet A →
      (∀ᵐ ω ∂P, Act (F ω) m →
        ((ob prior F m ω ∈ A ↔ ∃ n, Gate s (Rv L) r (chm prior F e φ m ω) ((F ω).cursor m).w (bs n)) ∧
        (ob prior F m ω ∈ A →
          First s (Rv L) r (chm prior F e φ m ω) ((F ω).cursor m).w (sel (ob prior F m ω)) ∧
          bsel s (Rv L) r (chm prior F e φ m ω) ((F ω).cursor m).w = bs (sel (ob prior F m ω))))) →
      ∀ᶠ j : ℕ in atTop,
        NullMeasurableSet {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ EE A sel ε (Rv L) j} P ∧
        ∃ (Γ : ℕ → Curve → ℝ × ℝ) (θ : Kernel Ω Curve), IsMarkovKernel θ ∧ (∀ n, Measurable (Γ n)) ∧
          (∀ n, ∀ a ∈ ES (gst (bs n) ε (Rv L) j), Γ n (cutM (gst (bs n) ε (Rv L) j) a) =
              (sI W0 (bs n) (Tm (gst (bs n) ε (Rv L) j) a) a).2) ∧
          (∀ (A' : Set (Ob X₀ × Curve)) (D : Set Curve), MeasurableSet A' → MeasurableSet D →
            ∫⁻ ω in (fun ω => (ob prior F m ω, cc sel ε (Rv L) j (ob prior F m ω, stg (F ω) m))) ⁻¹' A',
              θ ω D ∂P.restrict {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ EE A sel ε (Rv L) j} =
            ∫⁻ ω in (fun ω => (ob prior F m ω, cc sel ε (Rv L) j (ob prior F m ω, stg (F ω) m))) ⁻¹' A',
              K2 k a₁ a₂ (Γ (sel (ob prior F m ω)) (cc sel ε (Rv L) j (ob prior F m ω, stg (F ω) m))) D
                ∂P.restrict {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ EE A sel ε (Rv L) j}) ∧
          (P ⊗ₘ θ) {z | Act (F z.1) m ∧ (∃ n, Gate s (Rv L) r (chm prior F e φ m z.1)
              ((F z.1).cursor m).w (bs n)) ∧ (stg (F z.1) m).life = ⊤ ∧
              ¬ InGood (F z.1) (fillChart (φ (e (prior z.1)))) (Rv L) r (Real.exp (-L) * r) ε j m z.2} ≤
            ENNReal.ofReal (C * Real.exp (-c * L)) := by
  obtain ⟨C₁, ε₀, hC₁, hε₀, hms⟩ := cut_miss hk hG h1 h2
  obtain ⟨C₂, c₂, hC₂, hc₂, hkr⟩ := cut_ker hk hG h1 h2 hε₀
  obtain ⟨K₃, c₃, hK₃, hc₃, hct⟩ := cut_le hk hB
  have hπ : 0 < Real.pi / eA := div_pos Real.pi_pos eA_pos
  set c : ℝ := min (min (Real.pi / eA * (1 / 4)) (Real.pi / eA * c₂)) (min c₃ 1) with hc
  have hc0 : 0 < c := by positivity
  set D₁ := C₁ * Real.exp (1 / 4 * (4 + Real.log 2)) with hD₁
  set D₂ := C₂ * Real.exp (c₂ * (4 + Real.log 2)) with hD₂
  refine ⟨D₁ + 1 + D₂ + K₃, c, ε₀, by positivity, hc0, hε₀, ?_⟩
  intro Ω X₀ Z _ _ _ _ _ P _ s N₀ prior F e φ hF r L hr hL m hm htot sel A hsel hA hgs
  have hR2 := Rv_two L
  have hR0 : 0 < Rv L := by linarith
  have hEL : ∀ c', c ≤ c' → Real.exp (-c' * L) ≤ Real.exp (-c * L) := fun c' h =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg h) hL)
  have hgate : ∀ᵐ ω ∂P, Act (F ω) m → ob prior F m ω ∈ A →
      (∃ l ∈ G, ∃ r ∈ G, ((F ω).cursor m).w.hasWeights l r) ∧ ((F ω).cursor m).w.total .left = a₁ ∧
        ((F ω).cursor m).w.total .right = a₂ ∧
        ∀ x ∈ ((F ω).cursor m).w.marks, |x| ≤ bs (sel (ob prior F m ω)) := by
    filter_upwards [hF.good, htot, hgs] with ω ⟨a1, a2, a3, a4, a5⟩ a6 a7 hact hz
    refine ⟨⟨_, a5 m hm hact.1 .left, _, a5 m hm hact.1 .right, rfl, rfl⟩, (a6 hact).1, (a6 hact).2, ?_⟩
    have hg := ((a7 hact).2 hz).1.1.1
    exact marks_le (bs_pos _).le hg
  have hη : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-L)) := ENNReal.ofReal_pos.2 (Real.exp_pos _)
  filter_upwards [hms ε₀ le_rfl hF.fresh hF.hk hF.hs m hR2 hsel hA hgate hη] with j hj
  choose Γ hΓm hΓ using fun n => exists_gap (bs n) ε₀ (Rv L) j
  obtain ⟨hE, θ, hθ, hrec, hthr⟩ := hkr hF.fresh hF.hk hF.hs m j hR2 hsel hA hgate hΓm hΓ
  refine ⟨hE, Γ, θ, hθ, hΓm, hΓ, hrec, ?_⟩
  set E : Set Ω := {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ EE A sel ε₀ (Rv L) j} with hEd
  -- the cut comes low
  have hcl := hct hF.fresh hF.hk hF.hs hF.he hF.hφ hR0 hr hL m
    (H := fun n => (gst (bs n) ε₀ (Rv L) j).hits) (κ := fun n => (gst (bs n) ε₀ (Rv L) j).cut)
    (fun n => (gst_valid _ _ _ _).1) (fun n => (gst_valid _ _ _ _).2.1)
    (fun n => cut_sub (gst_valid _ _ _ _)) (hF.good.mono fun ω h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  -- the sample is not the rest
  have hsr : (P ⊗ₘ θ) {z | z.1 ∈ E ∧ z ∈ {z : Ω × Curve | z.2 ≠ rr sel ε₀ (Rv L) j
      (ob prior F m z.1, stg (F z.1) m)}} ≤ ENNReal.ofReal (C₂ * Rv L ^ (-c₂)) := by
    have hZE : AEMeasurable (fun ω => (ob prior F m ω, stg (F ω) m)) (P.restrict E) :=
      (ae_ob_act hF.fresh hF.hk m).mono_measure (Measure.restrict_mono (fun _ h => h.1) le_rfl)
    have hUm : MeasurableSet {q : (Ob X₀ × Stage) × Curve | q.2 ≠ rr sel ε₀ (Rv L) j q.1} :=
      (measurableSet_eq_fun measurable_snd ((measurable_rr hsel ε₀ (Rv L) j).comp measurable_fst)).compl
    exact (joint_restrict hE _).trans ((joint_apply hZE hUm).trans_le hthr)
  have hev := ae_iff.2 (le_antisymm ((joint_fst (θ := θ) _).trans (ae_iff.1 (hF.good.and hgs)).le) bot_le)
  refine (measure_mono_ae (t := ({z | z.1 ∈ {ω | Act (F ω) m ∧ ob prior F m ω ∈ A ∧ (stg (F ω) m).life = ⊤ ∧
      (ob prior F m ω, stg (F ω) m) ∉ EE A sel ε₀ (Rv L) j}} ∪
      {z | z.1 ∈ E ∧ z ∈ {z : Ω × Curve | z.2 ≠ rr sel ε₀ (Rv L) j (ob prior F m z.1, stg (F z.1) m)}}) ∪
      {z | z.1 ∈ {ω | Act (F ω) m ∧ ∃ n, First s (Rv L) r (fillChart (φ (e (prior ω))) ∘
          ((F ω).cursor m).chart) ((F ω).cursor m).w n ∧ pth (F ω) m ∈ (gst (bs n) ε₀ (Rv L) j).hits ∧
          ((gst (bs n) ε₀ (Rv L) j).cut (pth (F ω) m)).trace ⊆ lowC (Rv L * bs n) ∧
          ∃ q ∈ ((gst (bs n) ε₀ (Rv L) j).cut (pth (F ω) m)).trace,
            fillChart (φ (e (prior ω))) (((F ω).cursor m).chart q) ∈ lowC (Real.exp (-L) * r)}}) ?_).trans ?_
  · filter_upwards [hev] with z ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ ⟨hact, hg, hl, hn⟩
    by_contra hc
    simp only [mem_union, not_or] at hc
    obtain ⟨⟨n1, n2⟩, n3⟩ := hc
    have hz : ob prior F m z.1 ∈ A := (a6 hact).1.2 hg
    obtain ⟨hfst, hbs⟩ := (a6 hact).2 hz
    have hEE : (ob prior F m z.1, stg (F z.1) m) ∈ EE A sel ε₀ (Rv L) j := by
      by_contra h; exact n1 ⟨hact, hz, hl, h⟩
    have hS : stp (F z.1) (fillChart (φ (e (prior z.1)))) (Rv L) r ε₀ j m =
        gst (bs (sel (ob prior F m z.1))) ε₀ (Rv L) j := by
      rw [stp, hF.hs, ← hbs]; rfl
    refine hn ?_
    unfold InGood
    rw [hS]
    refine ⟨hEE.2, ?_, fun q hq hlow => ?_⟩
    · by_contra h; exact n2 ⟨⟨hact, hEE⟩, h⟩
    · refine n3 ⟨hact, _, hfst, ?_, ?_, q, ?_, hlow⟩
      · exact (ES_spec (gst_valid _ _ _ _) hEE.2).2.1
      · have := cut_low (bs_pos _) hEE.2
        rwa [cutM_eq hEE.2.1] at this
      · rwa [cutM_eq hEE.2.1] at hq
  · refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
      (add_le_add ((joint_fst _).trans hj) hsr)) ((joint_fst _).trans hcl)).trans ?_)
    have hRp : ∀ x : ℝ, 0 ≤ Rv L ^ x := fun x => Real.rpow_nonneg hR0.le x
    rw [← ENNReal.ofReal_add (mul_nonneg hC₁.le (hRp _)) (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hC₁.le (hRp _)) (Real.exp_pos _).le)
        (mul_nonneg hC₂.le (hRp _)),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (mul_nonneg hC₁.le (hRp _)) (Real.exp_pos _).le)
        (mul_nonneg hC₂.le (hRp _))) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : C₁ * Rv L ^ (-(1 / 4 : ℝ)) ≤ D₁ * Real.exp (-c * L) := by
      rw [hD₁, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((Rv_pow (by norm_num)).trans ?_) hC₁.le
      exact mul_le_mul_of_nonneg_left (hEL _ ((min_le_left _ _).trans (min_le_left _ _))) (Real.exp_pos _).le
    have e2 : C₂ * Rv L ^ (-c₂) ≤ D₂ * Real.exp (-c * L) := by
      rw [hD₂, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((Rv_pow hc₂).trans ?_) hC₂.le
      exact mul_le_mul_of_nonneg_left (hEL _ ((min_le_left _ _).trans (min_le_right _ _))) (Real.exp_pos _).le
    have e3 : K₃ * Real.exp (-c₃ * L) ≤ K₃ * Real.exp (-c * L) :=
      mul_le_mul_of_nonneg_left (hEL _ ((min_le_right _ _).trans (min_le_left _ _))) hK₃.le
    have e4 : Real.exp (-L) ≤ Real.exp (-c * L) := by
      have := hEL 1 ((min_le_right _ _).trans (min_le_right _ _))
      rwa [neg_one_mul] at this
    linarith

end IGBlueprint.Lib.N10_7Fin
