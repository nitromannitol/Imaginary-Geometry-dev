import IGBlueprint.Lib.N72_7FinKfaOnc
import IGBlueprint.Lib.N72_7FinKfaRis
import IGBlueprint.Lib.N72_7FinKfaTwo
import IGBlueprint.Lib.N72_7FinFld

/-!
# Node 72.7: `FlankA` from its parts

`bas_ae`: `Bas` holds almost surely. `flk_nor`: the conclusion does not see the turn to the angle `0`. `flankA_of`: **`FlankA` from `MisLo`, `MisHi`, `LandStep`** and 42.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Kfa

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin.Roo (cv root_cv rf_of_root Rfo)
open IGBlueprint.Lib.N72_7Fin.Fkr (LanP FlankAt Flanks)
open IGBlueprint.Lib.N72_7Fin.Kfl (Later FlankA)
open _root_.IGBlueprint.Lib.N21_3 (Cset)

/-- **What is used of the path holds almost surely**, for all weights (ADAPTED COPY of a part of `Flk.nic_ae`). -/
theorem bas_ae {K c μ : ℝ} (hK0 : 0 < K) (hc : -2 < c) : ∀ᵐ r ∂radial K μ (.one 0 0 c), Bas r := by
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos.le⟩
  have hl : (CircleWord.one 0 0 c).legal := by
    have := N35_2Fin.one_legal (w := 0) (x := 0) h0 hc
    rwa [add_zero] at this
  obtain ⟨ε, he, hcl⟩ := N35_2Fin.exists_cls hl
  have hS : ∀ᵐ r ∂radial K μ (.one 0 0 c), r ∈ Cset ∧ ∃ B : Angle, r.solves K μ (.one 0 0 c) B := by
    obtain ⟨P, hP, F, X, hX, hXc, hL⟩ := exists_radialCode_experiment (μ := μ) hK0 hcl.ord (hcl.not_killed he)
    rw [← hL]
    exact ae_radial_of_experiment hX.2.1 hXc (hX.2.2.2.2.mono fun a ha => ⟨hXc a, _, ha⟩)
  have hW : ∀ᵐ r ∂radial K μ (.one 0 0 c), Whole r ∧ AllGen r.W := by
    have := Roo.ae_whole (μ := μ) (w := 0) hK0 hc h0
    have e1 : OneRadial K c μ 0 0 = radial K μ (.one 0 0 c) := by
      show radial K μ (.one 0 (0 + 0) c) = _
      rw [add_zero]
    rwa [e1] at this
  filter_upwards [hS, hW, one_start (μ := μ) hK0 hc] with r ⟨a1, B, a2⟩ ⟨a3, a4⟩ ⟨_, a6, _⟩
  have a7 := fun t : ℝ≥0 => a2.2 t (by rw [a3.life]; exact le_top)
  refine ⟨a3, a4, a1, fun t => ?_, fun t => ?_⟩
  · have h := (a7 t).1.2 ((finCongr (N33_1Fin.cut_len r (.one 0 0 c) t)).symm (0 : Fin 1))
    rw [N33_1Fin.cut_gap] at h
    rw [← one_gap c]; exact h
  · have h := (a7 t).2.2.1 (0 : Fin 1)
    rw [one_gap] at h
    exact ⟨h.1, by rw [a6]; exact h.2⟩

/-- The conclusion for one path. -/
def Fkq (r : Radial) : Prop := ∀ q : ℝ, Rfo r q → (∃ t, cv r t = ((1 + q : ℝ) : ℂ)) → Later r q → Flanks r q

/-- **The conclusion does not see the turn** (as `Flk.fla_nor`). -/
theorem flk_nor {c : ℝ} {u : Radial} (hA : AllGen u.W) (hC : u ∈ Cset) (h : Fkq (nor c u)) : Fkq u := by
  have hW := nor_W (c := c) hC
  have hW0 : (nor c u).W 0 = 0 := by rw [hW]; ring
  have hA' : AllGen (nor c u).W := by rw [hW]; exact N68_3Fin.allGen_turn hA _
  have hV : ∀ t, (nor c u).V 0 t = u.V 0 t - u.W 0 := fun t => by
    unfold nor
    rw [N35_2Fin.fus_eq _ hC, N21_2Fin.turnR_V0]
    have h3 := N35_2Fin.fusV_idx (.one 0 0 c) (u.V 0) ⟨0, Nat.zero_lt_one⟩ t
    have h4 : (CircleWord.one 0 0 c).offset ⟨0, Nat.zero_lt_one⟩ = 0 := by unfold CircleWord.offset CircleWord.turns; simp [CircleWord.one]
    rw [h4, sub_zero] at h3
    have h5 : (N35_2Fin.fusR (.one 0 0 c) u).V 0 t = u.V 0 t := h3
    rw [h5]; ring
  have hg : (nor c u).oneGap = u.oneGap := by
    funext t; unfold Radial.oneGap; rw [hV, hW]; ring
  have hcv : cv (nor c u) = cv u := by
    funext t; unfold cv
    rw [N57_2Fin.coverTip_turn hA hA' (c := -u.W 0) (fun t => congrFun hW t) t, hW0]; push_cast; ring
  have hE : ∀ (t : ℝ≥0) (ζ : ℂ), 0 ≤ ζ.im → Fnr.Et (nor c u) t (pt ζ) = Fnr.Et u t (pt ζ) := fun t ζ hζ => by
    unfold Fnr.Et
    rw [ite_eq_right (show pt ζ ≠ pole from OnePoint.coe_ne_infty _), ite_eq_right (show pt ζ ≠ pole from OnePoint.coe_ne_infty _), N59_2Fin.value_pt, hW0, hW, Flk.cov_turn hA _ hζ]
    congr 2; push_cast; ring
  intro q h1 h2 h3
  obtain ⟨b1, l, hl, b2⟩ := h q (by unfold Rfo; rw [hcv]; exact h1) (by rw [hcv]; exact h2) (by unfold Later; rw [hcv]; exact h3)
  rw [hcv] at b1
  refine ⟨b1, l, hl, fun s hs t ht => ?_⟩
  obtain ⟨c1, c2, ν, c3, c4⟩ := b2 s hs t (by unfold LanP; rw [hcv]; exact ht)
  refine ⟨by rw [← hg]; exact c1, fun x hx y hy e => c2 hx hy ?_, ν, c3, fun θ hθ => ⟨?_, (c4 θ hθ).2⟩⟩
  · obtain ⟨ζ, rfl, hζ⟩ := hx
    obtain ⟨ξ, rfl, hξ⟩ := hy
    rw [hE t ζ hζ, hE t ξ hξ]; exact e
  · rw [← (c4 θ hθ).1]; exact (hE t θ (by simp)).symm

/-- At the critical weight `1 + q` is visited (ADAPTED COPY of a part of `rf_of_root`). -/
theorem root_copy {K : ℝ} {e : Prop} {r : Radial} {Y : Curve} {Z : BankPair} {q : ℝ} {V : Chamber} (hw : Whole r) (hA : AllGen r.W) (h : Root K e r Y Z q V) (he : e) :
    ∃ t, cv r t = ((1 + q : ℝ) : ℂ) := by
  have hq := h.foot
  obtain ⟨t, ht, h1, -⟩ := h.line he
  have h2 : realPt (1 + q) ∈ (Z .left).trace := by
    refine N6_4Fin.trace_part_sub ht.1.le ht.2.le le_rfl ?_
    rw [h1, N62_7Fin.Slit.line_trace, uIcc_of_ge (by linarith [hq.1])]
    exact ⟨1 + q, ⟨by linarith [hq.1], le_rfl⟩, rfl⟩
  obtain ⟨v, hv, he⟩ := (h.walls .left).2.2.1 h2
  have hv1 : v < 1 := lt_of_le_of_ne hv.2 fun h3 => by
    rw [h3, show Y.run 1 = pole from h.finish] at he
    exact OnePoint.infty_ne_coe _ he
  obtain ⟨s, hs⟩ := (root_cv hw hA h).1 v ⟨hv.1, hv1⟩
  exact ⟨s, OnePoint.coe_injective (hs.symm.trans he)⟩

/-- **`FlankA` from its three open parts** and 42.2. -/
theorem flankA_of (h42 : N72_2Fin.Open42_2L) (s1 : MisLo) (s2 : MisHi) (s3 : LandStep) : FlankA := by
  intro p hp hc
  have hK : 4 < p.K := hp.1.1
  have hK0 : 0 < p.K := by linarith
  have hc2 : -2 < crit p.K := by unfold crit; linarith
  have h2 : crit p.K < avoid p.K := by unfold crit avoid; linarith
  have hM : ∀ᵐ r ∂radial p.K (-p.b / √p.K) (.one 0 0 (crit p.K)), Mis r := by
    rcases lt_or_ge p.K 8 with h8 | h8
    · exact s1 h42 _ _ hK h8
    · exact s2 h42 _ _ h8
  have key : ∀ᵐ r ∂radial p.K (-p.b / √p.K) (.one 0 0 p.c), Fkq r := by
    rw [hc]
    filter_upwards [bas_ae (μ := -p.b / √p.K) hK0 hc2, Fld.denseStep h42 h42 p.K (crit p.K) (-p.b / √p.K) hK le_rfl h2, hM, s3 p.K (-p.b / √p.K) hK,
      riseStep p.K (-p.b / √p.K) hK, leaveStep p.K (-p.b / √p.K) hK] with r a1 a2 a3 a4 a5 a6 q b1 b2 b3
    exact flanks_of a1 a2 a3 a4 a5 a6 b1 b2 b3
  have hlife : ∀ᵐ r ∂rad p, r.life = ⊤ := (sound' p hp).mono fun r h => h.life
  have h3 : ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) → Fkq (r.rest (T p r)) ∧ AllGen (r.rest (T p r)).W := by
    filter_upwards [Flk.fut_ae hp key, sound' p hp, ae_sol hp hlife] with r h1 h2 h3 hf
    have hA := N28_1Fin.allGen_shift h2.gen (T p r)
    exact ⟨flk_nor hA ⟨h3.contW.comp (continuous_const.add continuous_id), fun i => (h3.contV i).comp (continuous_const.add continuous_id)⟩ (h1 hf), hA⟩
  filter_upwards [pairStep p hp _ h3, pairStep p hp _ (ae_good used72 hp)] with x h4 h5 hf d hd hL
  obtain ⟨h6, hA⟩ := h4 hf
  have hG := h5 hf
  have hw : Whole (N72_4Fin.fut p x).1 :=
    N61_2Fin.whole_rest ⟨hG.sound.life, hG.sound.valid, hG.sound.zero, hG.sound.cont⟩ hG.sound.gen (collisionTime p x)
  have hr := N72_4Fin.root_u hd
  exact h6 d.foot (rf_of_root hw hA hr) (root_copy hw hA hr ((crit_iff hp) ▸ hc)) hL

end IGBlueprint.Lib.N72_7Fin.Kfa
