import IGBlueprint.Lib.N13_2FinRel

/-!
# Node 13.2: a null payoff of one pass is null for the linked pass

`pass_zero`: if a payoff vanishes almost surely at the end of a pass, then the corresponding payoff
vanishes almost surely at the end of every linked pass.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Fit Emb Trav Walk map_facts)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {u v : Wall} {E : SphereMap}

theorem life_top_iff {w : Word} {α : Stage} (h : Fit s w α) : α.life = ⊤ ↔ α.path.finish = pole := by
  constructor
  · exact fun hl => StrongMarkov.path_finish' h.gen hl
  · intro hf
    by_contra hl
    obtain ⟨y, S, -⟩ := h.stop_at (lt_top_iff_ne_top.2 hl)
    rw [S.fin] at hf
    exact OnePoint.coe_ne_infty _ hf

/-- The terminal condition of a pair of payoffs. -/
def Term (k : ℝ) (s : Side) (v u : Wall) (E : SphereMap) (Φ' Φ : Curve → ℝ≥0∞)
    (G' G : Curve → Prop) : Prop :=
  ∀ (x' x : St) (c' c : Curve), Inv k s v x' → Inv k s u x → N8_1Fin.Ends s x' c' → N8_1Fin.Ends s x c →
    arcOf x c = (arcOf x' c').map E → G' (arcOf x' c') → G (arcOf x c) → Φ (arcOf x c) = 0 →
    Φ' (arcOf x' c') = 0

/-- **Null payoffs along linked passes.** -/
theorem pass_zero (hk : ordinary k) (hE : Emb E) {Φ' Φ : Curve → ℝ≥0∞} {G' G : Curve → Prop}
    (hT : Term k s v u E Φ' Φ G' G) (n : ℕ) :
    ∀ x' x : St, Inv k s v x' → Inv k s u x → Link s E x' x →
      gd k s Φ' G' (fun _ => True) n x' → gd k s Φ G (fun _ => True) n x →
      val k s Φ n x = 0 → val k s Φ' n x' = 0 := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro x' x hx' hx hL hg' hg h0
    obtain ⟨hp, F, T, a, b, hF, hch, hw, hm⟩ := id hL
    have hrr : x.2.1.ready ↔ x'.2.1.ready := by rw [hw]; exact mvW_ready hF.zero hx'.ord
    by_cases hr' : x'.2.1.ready
    · have hr := hrr.2 hr'
      obtain ⟨-, h1, -⟩ := hg
      obtain ⟨-, h1', -⟩ := hg'
      obtain ⟨g1, g2⟩ := h1 hr
      obtain ⟨-, g2'⟩ := h1' hr'
      rw [val, ite_eq_left hr, lintegral_eq_zero_iff' g1] at h0
      rw [val, ite_eq_left hr']
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      have hf := ae_fit (aeFit hk s) hk hx hr
      have hf' := ae_fit (aeFit hk s) hk hx' hr'
      have hac := stage_side hk hF hr' (fun r h => hx'.hgt.cum_opp hk hx'.ord h) fun r h => by
        have := hx.hgt.cum_opp hk hx.ord h
        rwa [hw] at this
      rw [← hw] at hac
      have hsub : ∀ᵐ c ∂chordal k x'.2.1, c.trace ⊆ closure half := by
        filter_upwards [hf'] with c hc
        have := hc.2.2.walk.sub
        rwa [hc.1] at this
      have hmF := N17_2Chart.aemeasurable_map isClosed_closure.isCompact hF.emb.cont hsub
      filter_upwards [ae_of_ae_map hmF (hac.ae_le (h0.and (g2.and hf))), hf', g2'] with c h2 h3 h4
      obtain ⟨k1, k2, k3, k4, k5⟩ := h2
      obtain ⟨m1, m2, m3⟩ := h3
      set α' := rdr k x'.2.1 c
      set α := rdr k x.2.1 (c.map F)
      have hc : α.path = α'.path.map F := by rw [k3, m1]
      have hends := map_facts m3.walk.sub hF.emb.cont
      have hlife : α'.life = ⊤ ↔ α.life = ⊤ := by
        rw [life_top_iff m3, life_top_iff k5, hc, hends.2.1]
        constructor
        · intro h; rw [h, hF.emb.inf]
        · intro h
          exact hF.emb.inj (m3.walk.sub (N7_3Fin.finish_mem _)) N17_2Chart.pole_mem
            (h.trans hF.emb.inf.symm)
      show outS Φ' _ x' α' = 0
      change outS Φ _ x α = 0 at k1
      unfold outS at k1 ⊢
      by_cases hl : α'.life = ⊤
      · have hl2 := hlife.1 hl
        rw [ite_eq_left hl]
        rw [ite_eq_left hl2] at k1
        refine hT x' x α'.path α.path hx' hx (Or.inl ⟨hr', α', m3, hl, rfl⟩)
          (Or.inl ⟨hr, α, k5, hl2, rfl⟩) ?_ (h4.1 hl) (k2.1 hl2) k1
        rw [hc]
        exact link_arc hE.cont hx' hp hF.emb hch m3.walk
      · have hl2 : α.life ≠ ⊤ := fun h => hl (hlife.2 h)
        rw [ite_eq_right hl]
        rw [ite_eq_right hl2] at k1
        exact ih _ _ (inv_act hx' m3 hl) (inv_act hx k5 hl2)
          (link_act hE hx' hx hp hF hch hw hm m3 hl k5 hl2 hc) (h4.2 hl) (k2.2 hl2) k1
    · have hr : ¬ x.2.1.ready := hrr.not.2 hr'
      have hs : sit s x.2.1 = T '' sit s x'.2.1 := by rw [hw, sit_mv hF.zero]
      by_cases hE' : sit s x'.2.1 = ∅
      · have hE2 : sit s x.2.1 = ∅ := by rw [hs, hE', image_empty]
        rw [val, ite_eq_right hr, ite_eq_left hE2] at h0
        rw [val, ite_eq_right hr', ite_eq_left hE']
        refine hT x' x _ _ hx' hx (Or.inr ⟨hr', hE', rfl⟩) (Or.inr ⟨hr, hE2, rfl⟩) ?_
          ((hg'.2.2 hr').1 hE') ((hg.2.2 hr).1 hE2) h0
        conv_lhs => rw [← ray_map hF]
        exact link_arc hE.cont hx' hp hF.emb hch (N7_3Fin.last_alongRay s).walk
      · have hE2 : sit s x.2.1 ≠ ∅ := by
          rw [hs]
          exact fun h => hE' (image_eq_empty.1 h)
        rw [val, ite_eq_right hr, ite_eq_right hE2] at h0
        rw [val, ite_eq_right hr', ite_eq_right hE']
        exact ih _ _ (inv_con hk hx' hr' hE').2 (inv_con hk hx hr hE2).2
          (link_con hk hE hx' hp hF hch hw hm hr' hE') ((hg'.2.2 hr').2 hE') ((hg.2.2 hr).2 hE2) h0

/-- The start of two linked passes. -/
theorem link_ini {T : ℝ ≃o ℝ} {a b : ℝ} (hE : Inc s E T a b) (hv : v.valid) (hu : u = mvU (reO s T) v) :
    Link s E (ini k s v) (ini k s u) := by
  have hr0 : reO s T 0 = 0 := by rw [reO_apply, mul_zero, hE.zero, mul_zero]
  refine ⟨?_, E, T, a, b, hE, fun z hz => ?_, ?_, ?_⟩
  · show Curve.const (pt 0) = (Curve.const (pt 0)).map E
    have h1 : (Curve.const (pt 0)).map E = Curve.const (E (pt 0)) := by
      rw [show Curve.const (pt 0) = Curve.ofRaw (ContinuousMap.const _ (pt 0)) from
        N17_2Chart.ofFun_eq fun _ => rfl, N17_2Chart.map_ofRaw (K := {pt 0}) isCompact_singleton
          (fun _ => rfl) (continuousOn_singleton _ _)]
      exact (N17_2Chart.ofFun_eq fun _ => rfl).symm
    rw [h1, hE.fix]
  · rw [ch_ini v hz, ch_ini u (hE.emb.maps hz)]
    rfl
  · show passWord k s u = mvW T (passWord k s v)
    unfold passWord
    rw [hu, N7_3Fin.change_steps hv, N7_3Fin.change_steps (mvU_valid hr0 hv)]
    have hs : (mvU (reO s T) v).steps.map (fun x => (s.sign * x.1, x.2)) =
        mvM T (v.steps.map fun x => (s.sign * x.1, x.2)) := by
      simp only [mvU, mvM, List.map_map]
      refine List.map_congr_left fun m _ => ?_
      refine Prod.ext ?_ rfl
      show s.sign * reO s T m.1 = T (s.sign * m.1)
      rw [reO_apply, ← mul_assoc, N7_3Fin.sign_sq, one_mul]
    simp only [Wall.marks, hs]
    cases s <;> simp [Side.select, mvW, mvM, mvU, hE.zero]
  · intro σ m hm
    have ho := N7_3Fin.passWord_ordered (k := k) (s := s) hv
    refine gap_side hE.incl.apos ?_
    rcases side_cases s σ with rfl | rfl
    · exact N7_3Fin.signs ho σ m hm
    · have h1 : (passWord k s v).atSide s.opp = [(0, avoid k)] := by
        unfold passWord
        cases s <;> rfl
      change m ∈ (passWord k s v).atSide s.opp at hm
      rw [h1, List.mem_singleton] at hm
      rw [hm]
      simp

end IGBlueprint.Lib.N13_2Fin
