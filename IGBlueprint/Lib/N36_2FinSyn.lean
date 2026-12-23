import IGBlueprint.Lib.N36_2FinCrv
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 36.2, step `BlockStep`: clocks

`NC F`: the path `F` is constant on no interval. Two such paths which give the same curve differ by an increasing change of the clock
(`same_clock`). `sync`: if the image of `A` is a part of the curve of `E`, then the time of `A` is an increasing function of the time
of `E`. `Cvx S`: the closure of the set of times `S` is an interval; this property does not depend on the clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint

local notation "I" => unitInterval

/-- The path is constant on no interval. -/
def NC (F : ℝ → Sph) : Prop := ∀ a ∈ I, ∀ b ∈ I, a < b → ∃ t ∈ Icc a b, F t ≠ F a

theorem raw_iso {p : RawCurve} (h : ∀ a b : I, a < b → ∃ t, a ≤ t ∧ t ≤ b ∧ p t ≠ p a) :
    ∃ e : I ≃o I, ∀ t, (Curve.ofRaw p).run (e t) = p t := by
  obtain ⟨t, -, -, ht⟩ := h 0 1 zero_lt_one
  have hL : 0 < Curve.clock p 1 := N5_2.clock_pos_of_ne p ht
  have hm : StrictMono (N4_3Rep.Phi p) := (N4_3Rep.Phi_mono p).strictMono_of_injective fun a b hab => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · obtain ⟨t, h1, h2, h3⟩ := h a b hl
      exact h3 (N1_1.const_of_Phi_eq hL hl.le hab ⟨h1, h2⟩)
    · obtain ⟨t, h1, h2, h3⟩ := h b a hl
      exact h3 (N1_1.const_of_Phi_eq hL hl.le hab.symm ⟨h1, h2⟩)
  refine ⟨hm.orderIsoOfSurjective _ (N4_3Rep.Phi_surj p hL), fun t => ?_⟩
  exact (N1_2.run_eq_rep _ _).trans (N1_1.rep_ofRaw_Phi hL t)

/-- The raw curve of a path. -/
theorem exists_raw {F : ℝ → Sph} (hF : ContinuousOn F I) : ∃ p : RawCurve, (∀ t : I, p t = F t) ∧ Curve.ofFun F = Curve.ofRaw p := by
  refine ⟨⟨fun t => F t, hF.comp_continuous continuous_subtype_val fun t => t.2⟩, fun t => rfl, ?_⟩
  exact N17_2Chart.ofFun_eq fun t => rfl

theorem NC.raw {F : ℝ → Sph} (h : NC F) {p : RawCurve} (hp : ∀ t : I, p t = F t) :
    ∀ a b : I, a < b → ∃ t, a ≤ t ∧ t ≤ b ∧ p t ≠ p a := fun a b hab => by
  obtain ⟨t, ht, hne⟩ := h a a.2 b b.2 hab
  exact ⟨⟨t, a.2.1.trans ht.1, ht.2.trans b.2.2⟩, ht.1, ht.2, by rw [hp, hp]; exact hne⟩

/-- **The clock of a path which is constant on no interval.** -/
theorem run_iso {F : ℝ → Sph} (hF : ContinuousOn F I) (h : NC F) : ∃ e : I ≃o I, ∀ t : I, (Curve.ofFun F).run (e t) = F t := by
  obtain ⟨p, hp, he⟩ := exists_raw hF
  obtain ⟨e, h1⟩ := raw_iso (h.raw hp)
  exact ⟨e, fun t => by rw [he, h1, hp]⟩

/-- **Two paths with the same curve differ by a change of the clock.** -/
theorem same_clock {F G : ℝ → Sph} (hF : ContinuousOn F I) (hG : ContinuousOn G I) (nF : NC F) (nG : NC G)
    (h : Curve.ofFun F = Curve.ofFun G) : ∃ e : I ≃o I, ∀ t : I, F t = G (e t) := by
  obtain ⟨e₁, h1⟩ := run_iso hF nF
  obtain ⟨e₂, h2⟩ := run_iso hG nG
  refine ⟨e₁.trans e₂.symm, fun t => ?_⟩
  rw [← h1, ← h2, h, OrderIso.trans_apply, OrderIso.apply_symm_apply]

/-- **The time of a part.** -/
theorem sync {A a : Curve} {E : ℝ → Sph} {f : SphereMap} {α β : ℝ} (hE : ContinuousOn E I) (nE : NC E) (ha : a = Curve.ofFun E)
    (hα : α ∈ I) (hβ : β ∈ I) (hlt : α < β) (hf : ContinuousOn (f ∘ A.run) I) (nA : NC (f ∘ A.run)) (h : A.map f = a.part α β) :
    ∃ (e : I ≃o I) (g : I → I), StrictMono g ∧ Continuous g ∧ e (g 0) = ⟨α, hα⟩ ∧ e (g 1) = ⟨β, hβ⟩ ∧ (∀ t : I, a.run (e t) = E t) ∧
      ∀ s : I, f (A.run s) = E (g s) := by
  subst ha
  obtain ⟨e, he⟩ := run_iso hE nE
  have hm : ∀ s : I, α + (β - α) * s ∈ I := fun s => by
    have h1 := mul_nonneg (sub_nonneg.2 hlt.le) s.2.1
    have h2 : (β - α) * s ≤ β - α := mul_le_of_le_one_right (by linarith) s.2.2
    exact ⟨by linarith [hα.1], by linarith [hβ.2]⟩
  set lm' : I → I := fun s => ⟨α + (β - α) * s, hm s⟩ with hl
  have lm : StrictMono lm' := fun s t hst => by
    show α + (β - α) * (s : ℝ) < α + (β - α) * t
    have : (s : ℝ) < t := hst
    nlinarith
  have lc : Continuous lm' := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  set G : ℝ → Sph := fun s => (Curve.ofFun E).run (α + (β - α) * s) with hG
  have hG1 : ∀ s : I, G s = E (e.symm (lm' s)) := fun s => by
    rw [← he, OrderIso.apply_symm_apply]
  have hGc : ContinuousOn G I := by
    have : Continuous G := (cont _).comp (by fun_prop)
    exact this.continuousOn
  have nG : NC G := by
    intro s hs t ht hst
    have h1 : e.symm (lm' ⟨s, hs⟩) < e.symm (lm' ⟨t, ht⟩) := e.symm.strictMono (lm hst)
    obtain ⟨x, hx, hne⟩ := nE _ (e.symm (lm' ⟨s, hs⟩)).2 _ (e.symm (lm' ⟨t, ht⟩)).2 h1
    have hx1 : x ∈ I := ⟨(e.symm (lm' ⟨s, hs⟩)).2.1.trans hx.1, hx.2.trans (e.symm (lm' ⟨t, ht⟩)).2.2⟩
    have h2 : lm' ⟨s, hs⟩ ≤ e ⟨x, hx1⟩ := (OrderIso.symm_apply_le e).1 hx.1
    have h3 : e ⟨x, hx1⟩ ≤ lm' ⟨t, ht⟩ := (OrderIso.le_symm_apply e).1 hx.2
    have h2' : α + (β - α) * s ≤ (e ⟨x, hx1⟩ : ℝ) := h2
    have h3' : (e ⟨x, hx1⟩ : ℝ) ≤ α + (β - α) * t := h3
    have hd : 0 < β - α := sub_pos.2 hlt
    refine ⟨((e ⟨x, hx1⟩ : ℝ) - α) / (β - α), ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hd]; nlinarith
    · rw [div_le_iff₀ hd]; nlinarith
    · have e1 : α + (β - α) * (((e ⟨x, hx1⟩ : ℝ) - α) / (β - α)) = e ⟨x, hx1⟩ := by field_simp; ring
      have e2 : G s = E (e.symm (lm' ⟨s, hs⟩)) := hG1 ⟨s, hs⟩
      rw [e2]
      show (Curve.ofFun E).run (α + (β - α) * (((e ⟨x, hx1⟩ : ℝ) - α) / (β - α))) ≠ _
      rw [e1, he]
      exact hne
  obtain ⟨e₁, h1⟩ := same_clock hf hGc nA nG h
  refine ⟨e, fun s => e.symm (lm' (e₁ s)), fun s t hst => e.symm.strictMono (lm (e₁.strictMono hst)),
    e.symm.continuous.comp (lc.comp e₁.continuous), ?_, ?_, he, fun s => ?_⟩
  · rw [OrderIso.apply_symm_apply]
    refine Subtype.ext ?_
    show α + (β - α) * ((e₁ 0 : I) : ℝ) = α
    rw [show e₁ 0 = 0 from map_bot e₁]; simp
  · rw [OrderIso.apply_symm_apply]
    refine Subtype.ext ?_
    show α + (β - α) * ((e₁ 1 : I) : ℝ) = β
    rw [show e₁ 1 = 1 from map_top e₁]; simp
  · exact (h1 s).trans (hG1 _)

/-! ### Sets of times whose closure is an interval -/

/-- The closure of the set of times is an interval. -/
def Cvx (S : Set I) : Prop := (closure S).OrdConnected

theorem Cvx.image {S : Set I} (h : Cvx S) {g : I → I} (hc : Continuous g) : Cvx (g '' S) := by
  unfold Cvx
  rw [hc.isClosedMap.closure_image_eq_of_continuous hc]
  exact ((isPreconnected_iff_ordConnected.2 h).image g hc.continuousOn).ordConnected

theorem Cvx.preimage {S : Set I} {g : I → I} (hc : Continuous g) (hm : StrictMono g) (h : Cvx (g '' S)) : Cvx S := by
  unfold Cvx at h ⊢
  rw [hc.isClosedMap.closure_image_eq_of_continuous hc] at h
  refine ⟨fun x hx z hz y hy => ?_⟩
  obtain ⟨w, hw, e⟩ := h.out (mem_image_of_mem g hx) (mem_image_of_mem g hz) ⟨hm.monotone hy.1, hm.monotone hy.2⟩
  rwa [hm.injective e] at hw

/-- The real form: the closure of the set of times is the interval between its ends. -/
theorem Cvx.closure_eq {S : Set ℝ} (hS : S ⊆ I) (hn : S.Nonempty) (h : Cvx (Subtype.val ⁻¹' S : Set I)) :
    closure S = Icc (sInf S) (sSup S) := by
  have e : closure S = Subtype.val '' closure (Subtype.val ⁻¹' S : Set I) := by
    rw [← IsClosedEmbedding.closure_image_eq (isClosed_Icc.isClosedEmbedding_subtypeVal), Subtype.image_preimage_coe,
      inter_eq_right.2 hS]
  have h1 : (closure S).OrdConnected := by
    rw [e]
    exact ((isPreconnected_iff_ordConnected.2 h).image _ continuous_subtype_val.continuousOn).ordConnected
  have hb : BddBelow S := bddBelow_Icc.mono hS
  have ha : BddAbove S := bddAbove_Icc.mono hS
  refine Subset.antisymm ?_ ?_
  · exact closure_minimal (fun x hx => ⟨csInf_le hb hx, le_csSup ha hx⟩) isClosed_Icc
  · exact h1.out (csInf_mem_closure hn hb) (csSup_mem_closure hn ha)

theorem Cvx.of_closure {S : Set ℝ} (hS : S ⊆ I) {a b : ℝ} (h : closure S = Icc a b) : Cvx (Subtype.val ⁻¹' S : Set I) := by
  have e : closure S = Subtype.val '' closure (Subtype.val ⁻¹' S : Set I) := by
    rw [← IsClosedEmbedding.closure_image_eq (isClosed_Icc.isClosedEmbedding_subtypeVal), Subtype.image_preimage_coe,
      inter_eq_right.2 hS]
  refine ⟨fun x hx z hz y hy => ?_⟩
  have h1 : (x : ℝ) ∈ closure S := by rw [e]; exact mem_image_of_mem _ hx
  have h2 : (z : ℝ) ∈ closure S := by rw [e]; exact mem_image_of_mem _ hz
  rw [h] at h1 h2
  have h3 : (y : ℝ) ∈ closure S := by rw [h]; exact ⟨h1.1.trans hy.1, le_trans (show (y : ℝ) ≤ z from hy.2) h2.2⟩
  rw [e] at h3
  obtain ⟨w, hw, h4⟩ := h3
  rwa [Subtype.ext h4] at hw

end IGBlueprint.Lib.N36_2Fin
