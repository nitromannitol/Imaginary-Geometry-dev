import IGBlueprint.Lib.StrongMarkovVisit
import IGBlueprint.Lib.N6_3Leg

/-!
# Node 15.4: the stop at the first visit of a closed set, and legality at a random time

* `setStop K`, `setStop_valid`: the stop at the first visit of a closed set `K` (the proof of
  `StrongMarkov.visitStop_valid` with a closed set in place of a point);
* `ae_legal_all`: for a legal word whose lifetime is infinite, almost surely the reworded word is
  legal at all times simultaneously.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal unitInterval

namespace IGBlueprint.Lib.N15_4Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N6_3

/-- The stop at the first visit of a set. -/
def setStop (K : Set Sph) : PrefixStop where
  hits := {c | ∃ t : I, c.rep t ∈ K}
  cut c := c.through K

variable {K : Set Sph}

theorem ft_bdd (K : Set Sph) (c : Curve) :
    BddBelow (insert (1 : ℝ) {t ∈ I | c.run t ∈ K}) :=
  ⟨0, by
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.1⟩

theorem ft_mem (K : Set Sph) (c : Curve) : c.firstTime K ∈ I := by
  refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le (ft_bdd K c) (mem_insert _ _)⟩
  rintro x (rfl | hx)
  · exact zero_le_one
  · exact hx.1.1

theorem ft_le {c : Curve} {w : I} (h : c.rep w ∈ K) : c.firstTime K ≤ w := by
  refine csInf_le (ft_bdd K c) (mem_insert_of_mem _ ⟨w.2, ?_⟩)
  show c.run w ∈ K
  rw [N1_2.run_eq_rep]
  exact h

theorem ft_ge {c : Curve} {a : ℝ} (ha : a ≤ 1) (h : ∀ w : I, c.rep w ∈ K → a ≤ w) :
    a ≤ c.firstTime K := by
  refine le_csInf (insert_nonempty _ _) ?_
  rintro x (rfl | ⟨hx, hxA⟩)
  · exact ha
  · refine h ⟨x, hx⟩ ?_
    rw [← N1_2.run_eq_rep]
    exact hxA

theorem rep_ft (hK : IsClosed K) {c : Curve} (h : ∃ t : I, c.rep t ∈ K) :
    c.rep ⟨c.firstTime K, ft_mem K c⟩ ∈ K := by
  obtain ⟨t0, ht0⟩ := h
  rcases (N37_3.firstTime_le_iff hK c (c.firstTime K)).1 le_rfl with h1 | ⟨t, htτ, htA⟩
  · have hτ1 : c.firstTime K = 1 := le_antisymm (ft_mem K c).2 h1
    have ht01 : (t0 : ℝ) = 1 := le_antisymm t0.2.2 (hτ1 ▸ ft_le ht0)
    have e : (⟨c.firstTime K, ft_mem K c⟩ : I) = t0 := Subtype.ext (by
      show c.firstTime K = (t0 : ℝ)
      rw [hτ1, ht01])
    rw [e]
    exact ht0
  · have e : (⟨c.firstTime K, ft_mem K c⟩ : I) = t :=
      Subtype.ext (le_antisymm (ft_le htA) htτ)
    rw [e]
    exact htA

/-- **The stop at the first visit of a closed set is valid.** -/
theorem setStop_valid (hK : IsClosed K) : (setStop K).Valid := by
  have hmeas : MeasurableSet {c : Curve | ∃ t : I, c.rep t ∈ K} := by
    have e : {c : Curve | ∃ t : I, c.rep t ∈ K} =
        Curve.rep ⁻¹' {p : RawCurve | ∃ t : I, (t : ℝ) ≤ 1 ∧ p t ∈ K} := by
      ext c
      exact ⟨fun ⟨t, ht⟩ => ⟨t, t.2.2, ht⟩, fun ⟨t, _, ht⟩ => ⟨t, ht⟩⟩
    rw [e]
    exact CurveRepMeasurable.measurable_rep (N37_3.isClosed_meets hK 1).measurableSet
  refine ⟨hmeas, N37_3.measurable_through hK, fun c hc => ?_⟩
  have hτI : c.firstTime K ∈ I := ft_mem K c
  set τ := c.firstTime K with hτ
  show (c.part 0 τ).Prefix c ∧ ∀ d, (c.part 0 τ).Prefix d →
    (∃ t : I, d.rep t ∈ K) ∧ d.part 0 (d.firstTime K) = c.part 0 τ
  refine ⟨⟨τ, hτI, rfl⟩, fun d ⟨t, ht, hdt⟩ => ?_⟩
  have hrep : scaleRaw d.rep ⟨t, ht⟩ = scaleRaw c.rep ⟨τ, hτI⟩ := by
    rw [← rep_part d ht, ← rep_part c hτI, hdt]
  have hpt : ∀ u : I, d.rep (scaleI ⟨t, ht⟩ u) = c.rep (scaleI ⟨τ, hτI⟩ u) := fun u =>
    congrArg (fun p : RawCurve => p u) hrep
  have hcτ : c.rep ⟨τ, hτI⟩ ∈ K := rep_ft hK hc
  have hdt1 : d.rep ⟨t, ht⟩ ∈ K := by
    have := hpt 1
    rw [N1_1.scaleI_one, N1_1.scaleI_one] at this
    rw [this]
    exact hcτ
  refine ⟨⟨_, hdt1⟩, ?_⟩
  rw [← hdt]
  rcases eq_or_lt_of_le hτI.1 with hτ0 | hτ0
  · have hc0 : c.rep 0 ∈ K := by
      rw [show (0 : I) = ⟨τ, hτI⟩ from Subtype.ext hτ0]
      exact hcτ
    have hzτ : ∀ u : I, scaleI ⟨τ, hτI⟩ u = 0 := fun u => Subtype.ext (by
      show τ * u = 0
      rw [← hτ0, zero_mul])
    have hd0 : d.rep 0 = c.rep 0 := by
      have := hpt 0
      rwa [N1_1.scaleI_zero, N1_1.scaleI_zero] at this
    have hft : d.firstTime K = 0 := le_antisymm
      (by have := ft_le (K := K) (hd0.symm ▸ hc0); rwa [Set.Icc.coe_zero] at this) (ft_mem K d).1
    have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
    rw [hft, part_eq_scale d h0I, part_eq_scale d ht]
    congr 1
    ext u
    show d.rep (scaleI ⟨0, h0I⟩ u) = d.rep (scaleI ⟨t, ht⟩ u)
    rw [hpt u, hzτ u, show scaleI ⟨0, h0I⟩ u = 0 from Subtype.ext (zero_mul _), hd0]
  · have hft : d.firstTime K = t := by
      refine le_antisymm (ft_le hdt1) (ft_ge ht.2 fun w hw => ?_)
      by_contra hlt
      push Not at hlt
      have ht0 : 0 < t := lt_of_le_of_lt w.2.1 hlt
      let v : I := ⟨w / t, div_nonneg w.2.1 ht0.le, (div_le_one ht0).2 hlt.le⟩
      have hw' : scaleI ⟨t, ht⟩ v = w := Subtype.ext (by
        show t * (w / t) = w
        field_simp)
      have h2 := hpt v
      rw [hw'] at h2
      rw [h2] at hw
      refine absurd (ft_le hw) (not_le.2 ?_)
      show τ * (w / t) < τ
      exact mul_lt_of_lt_one_right hτ0 ((div_lt_one ht0).2 hlt)
    rw [hft]

/-! ### Legality at all times -/

open IGBlueprint.Lib.N6_3 in
/-- **Almost surely the reworded word is legal at all times**, for a legal word with infinite
lifetime. -/
theorem ae_legal_all {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal)
    (hlife : ∀ᵐ a ∂stageLaw k w, a.life = ⊤) (hcont : ∀ᵐ a ∂stageLaw k w, a ∈ ContStage) :
    ∀ᵐ a ∂stageLaw k w, ∀ t : ℝ≥0, (a.reword w t).legal := by
  have h1 : ∀ q : ℚ, ∀ᵐ a ∂stageLaw k w, Tied w (q : ℝ).toNNReal a := by
    intro q
    set t := (q : ℝ).toNNReal
    obtain ⟨e, X, hR, hXa, hlaw₀⟩ :=
      Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
    have hlaw : e.law.map X = stageLaw k w := hlaw₀
    have hlife' : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ := ae_of_ae_map hXa (by rw [hlaw]; exact hlife)
    rw [← hlaw]
    refine (ae_map_iff hXa (measurableSet_tied w t)).2 ?_
    have hRt : ∀ᵐ ω ∂e.law, ∀ i j : Fin w.right.length, w.xR i = w.xR j →
        (X ω).life = ⊤ → (X ω).V .right i = (X ω).V .right j := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
      by_cases hx : w.xR i = w.xR j
      · rcases le_total i j with hij | hij
        · filter_upwards [N2_6.ae_right_eq hR i j hij hx] with ω h _ hl
          exact h hl
        · filter_upwards [N2_6.ae_right_eq hR j i hij hx.symm] with ω h _ hl
          exact (h hl).symm
      · exact Eventually.of_forall fun ω hx' => absurd hx' hx
    obtain ⟨-, ⟨F, B, hEv⟩, -⟩ := hR
    filter_upwards [hEv.2.2.2.2.2, hRt, hlife'] with ω hp hr hl
    have hl' : ∀ i j : Fin w.left.length, w.xL i = w.xL j →
        (X ω).V .left i = (X ω).V .left j := by
      intro i j hx
      rcases le_total i j with hij | hij
      · exact left_eq_of_same_start hp hl i j hij hx
      · exact (left_eq_of_same_start hp hl j i hij hx.symm).symm
    have htl : (t : ℝ≥0∞) < (X ω).life := by rw [hl]; exact ENNReal.coe_lt_top
    exact ⟨fun i => hp.2.2.2.2.2.2.2.1 t htl i,
      fun i j hij => hp.2.2.2.2.2.2.1 t htl hij,
      fun j => hp.2.2.2.2.2.2.2.2.1 t htl j,
      fun i j hij => hp.2.2.2.2.2.2.2.2.2.1 t htl hij,
      fun i j hx => congrFun (hl' i j hx) t,
      fun i j hx => congrFun (hr i j hx hl) t⟩
  filter_upwards [ae_all_iff.2 h1, hcont] with a ha hc t
  refine legal_reword hw ?_
  have hW : Continuous fun s : ℝ => a.W s.toNNReal := hc.1.comp continuous_real_toNNReal
  have hL : ∀ i : Fin w.left.length, Continuous fun s : ℝ => a.toDrive.left w i s.toNNReal :=
    fun i => (hc.2 .left i.val).comp continuous_real_toNNReal
  have hRc : ∀ j : Fin w.right.length, Continuous fun s : ℝ => a.toDrive.right w j s.toNNReal :=
    fun j => (hc.2 .right j.val).comp continuous_real_toNNReal
  have key : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → (∀ q : ℚ, f q ≤ g q) → ∀ s, f s ≤ g s := by
    intro f g hf hg h s
    have hcl : IsClosed {s | f s ≤ g s} := isClosed_le hf hg
    exact Rat.denseRange_cast.induction_on (p := fun s => f s ≤ g s) s hcl h
  have et : ((t : ℝ)).toNNReal = t := Real.toNNReal_coe
  have key' : ∀ f g : ℝ≥0 → ℝ, Continuous (fun s : ℝ => f s.toNNReal) →
      Continuous (fun s : ℝ => g s.toNNReal) →
      (∀ q : ℚ, f (q : ℝ).toNNReal ≤ g (q : ℝ).toNNReal) → f t ≤ g t := by
    intro f g hf hg h
    have := key _ _ hf hg h (t : ℝ)
    simpa only [et] using this
  refine ⟨fun i => key' _ _ (hL i) hW fun q => (ha q).1 i,
    fun i j hij => key' _ _ (hL j) (hL i) fun q => (ha q).2.1 i j hij,
    fun j => key' _ _ hW (hRc j) fun q => (ha q).2.2.1 j,
    fun i j hij => key' _ _ (hRc i) (hRc j) fun q => (ha q).2.2.2.1 i j hij,
    fun i j hx => le_antisymm (key' _ _ (hL i) (hL j) fun q => ((ha q).2.2.2.2.1 i j hx).le)
      (key' _ _ (hL j) (hL i) fun q => ((ha q).2.2.2.2.1 i j hx).ge),
    fun i j hx => le_antisymm (key' _ _ (hRc i) (hRc j) fun q => ((ha q).2.2.2.2.2 i j hx).le)
      (key' _ _ (hRc j) (hRc i) fun q => ((ha q).2.2.2.2.2 i j hx).ge)⟩

end IGBlueprint.Lib.N15_4Fin
