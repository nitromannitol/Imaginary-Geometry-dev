import IGBlueprint.Lib.N72_9FinHitFar
import IGBlueprint.Lib.N72_9FinCov

/-!
# Node 72.9, `HitStep`: no bank passes the opening on another sheet, almost surely

`far_ae`: from 72.7, in both cases of the orientation. The random parts of `CoverStep` are not used; the argument along the path comes from 72.2.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N72_9FinHit
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_9Fin.Cut
open IGBlueprint.Lib.N72_9FinCov
open IGBlueprint.Lib.N72_2Fin (Whole)
open IGBlueprint.Lib.N72_2Fin.Fo (w_gen w_tip)
open IGBlueprint.ConeCollision (collisionTime reflected reverseDriver)

/-- The path is regular and has a continuous argument before `T`. -/
structure Wound (r : Radial) (T : ℝ≥0) : Prop where
  whole : Whole r
  arg : ∀ t < T, ∃ ω : ℂ → ℝ, ContinuousOn ω (r.trace t) ∧ ∀ z ∈ r.trace t, ArgOf (ω z) z

variable {r r' : Radial} {T : ℝ≥0}

/-- The reflected path. (ADAPTED COPY of `N72_9FinCov.swept_neg`.) -/
theorem wound_neg (hW : r'.W = fun t => -r.W t) (hl : r'.life = r.life) (h : Wound r T) : Wound r' T := by
  have hr := h.whole
  have htip : ∀ t, r'.tip t = conj (r.tip t) := fun t => by
    show radialTip r'.W t = _
    rw [hW]; exact N66_2Fin.tip_neg hr.cont (w_gen hr t)
  have htr : ∀ t z, z ∈ r'.trace t ↔ conj z ∈ r.trace t := fun t z => by
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by rw [htip, Complex.conj_conj]⟩
    · rintro ⟨s, hs, e⟩; exact ⟨s, hs, by rw [htip, e, Complex.conj_conj]⟩
  have hct : Continuous r'.tip := by
    rw [show r'.tip = fun t => conj (r.tip t) from funext htip]; exact Complex.continuous_conj.comp (w_tip hr)
  refine ⟨⟨hl.trans hr.life, ⟨hct.continuousOn, fun t _ => ?_⟩, ?_, by rw [hW]; exact hr.cont.neg⟩, fun t ht => ?_⟩
  · rw [hW]; exact N66_2Fin.gen_neg hr.cont fun s _ => w_gen hr s
  · rw [show r'.tip = fun t => conj (r.tip t) from funext htip]
    have := (Complex.continuous_conj.tendsto 0).comp hr.lim
    rwa [map_zero] at this
  · obtain ⟨ω, w1, w2⟩ := h.arg t ht
    refine ⟨fun z => -ω (conj z), (w1.comp Complex.continuous_conj.continuousOn fun z hz => (htr t z).1 hz).neg, fun z hz => ?_⟩
    have := argOf_conj (w2 _ ((htr t z).1 hz))
    rwa [Complex.conj_conj] at this

/-- **No bank passes the opening on another sheet**, at one sample. -/
theorem far_of {p : ConeProfile} {x : DiskPair} {TT : WalkTests} (hs : p.shape x (p.banks x)) (hS : Wound x.1 (collisionTime p x)) (hc : p.c = crit p.K)
    (ho : ConeCollision.oriented p x fun q y => ∃ d : ConeCollision, d.record q y ∧ d.OldLap TT q y ∧ d.glued q y) {y : ℝ} (hy1 : cpt y = pt 1)
    (hy : ax y ∈ (p.banks x).rim) : ax y = pole := by
  obtain ⟨hli, -, hocc⟩ := hs
  have hA0 : (p.lift x).start = pole := hli.2.1
  have hAc : ContinuousOn coneProjection (p.lift x).trace := (N61_1.continuous_dilation (k := -1) (by norm_num)).comp_continuousOn hli.2.2.2.2.1
  rcases ho with ⟨-, d, h1, h2, h3⟩ | ⟨-, g, -, -, hT, -, hl, hb, d, h1, h2, h3⟩
  · exact rim_far h1 h2 h3 hc hS.whole hS.arg hA0 hAc hy1 hy
  · have hm : ContinuousOn mirror (p.lift x).trace := N1_1.iso_mirror.continuous.continuousOn
    have hS' : Wound (reverseDriver p x.1) (collisionTime (reflected p) (reverseDriver p x.1, g)) := by rw [hT]; exact wound_neg rfl rfl hS
    have h4 : ∀ s, ax y ∈ (p.banks x s.opp).trace → ax (-y) ∈ ((reflected p).banks (reverseDriver p x.1, g) s).trace := fun s hz => by
      rw [hb s, N61_3Fin.map_trace N1_1.iso_mirror.continuous.continuousOn, ← mirror_ax]
      exact ⟨_, hz, rfl⟩
    have hy2 : cpt (-y) = pt 1 := by
      have e : cis y = 1 := OnePoint.coe_injective hy1
      show pt (cis (-y)) = pt 1
      rw [← conj_cis, e, map_one]
    have h5 := rim_far h1 h2 h3 hc hS'.whole hS'.arg (by
      rw [hl, (N9_3Fin.map_facts' (N9_8.isClosed_trace _).isCompact subset_rfl hm).1, hA0]; rfl) (by
      rw [hl, N61_3Fin.map_trace hm]; exact proj_mirror_cont hAc) hy2 (hy.elim (fun h => Or.inr (h4 .right h)) fun h => Or.inl (h4 .left h))
    have h6 : -y = 0 := ax_inj (h5.trans ax_zero.symm)
    rw [neg_eq_zero.1 h6, ax_zero]

/-- **Almost surely no bank of the example passes the opening on another sheet.** -/
theorem far_ae (h1 : type_of% @IGBlueprint.n72_1) (h7 : type_of% @IGBlueprint.n72_7) : ∀ᵐ x ∂boundaryConeExample.markedLaw, ∀ y : ℝ, cpt y = pt 1 →
    ax y ∈ (boundaryConeExample.banks x).rim → ax y = pole := by
  have h0 := period_pos
  have hp : boundaryConeExample.good := ex_good (r := period (dual 8)/2) (by linarith)
  have hc2 : -2 < boundaryConeExample.c := by rw [ex_c]; norm_num
  have hF : WalkTests.Full (dual boundaryConeExample.K) (fun _ _ => univ) := fun _ _ _ _ _ => ae_of_all _ fun _ => mem_univ _
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℂ, denseList hWin z := N43_1Fin.exists_dense hWin ⟨Complex.I, by
    show 0 < Complex.I.im; norm_num⟩
  filter_upwards [N72_2Fin.lifeStep _ hp hc2, n72_2 _ hp hc2 (fun _ => univ) (fun _ _ => Eventually.of_forall fun _ => mem_univ _) z hz,
    (h1 _ hp le_rfl).2.1 (fun _ _ => univ) hF, h7 _ hp le_rfl ex_avoid (fun _ _ => univ) hF] with x h3 h4 hC hO y hy1 hy
  have hS : Wound x.1 (collisionTime boundaryConeExample x) := by
    refine ⟨h3.1, fun t ht => ?_⟩
    have hT : ((collisionTime boundaryConeExample x : ℝ≥0) : ℝ≥0∞) = boundaryConeExample.fusionTime x.1 := ENNReal.coe_toNNReal (h3.2 ex_avoid).ne
    obtain ⟨-, -, -, -, -, hc, -⟩ := h4
    obtain ⟨t', h5, h6⟩ := exists_between ht
    obtain ⟨v, hv, B, hB⟩ := hc t t' h5 (by rw [← hT]; exact_mod_cast h6)
    exact arg_of_valid h3.1 hv.1.le hB.1
  refine far_of hC.1 hS ex_crit (TT := fun _ _ => univ) (hO.imp (fun h => ⟨h.1, ?_⟩) fun h => ⟨h.1, ?_⟩) hy1 hy
  · obtain ⟨-, d, a, b, c, -⟩ := h
    exact ⟨d, a, b, c⟩
  · obtain ⟨-, g, g1, g2, g3, g4, g5, g6, d, a, b, c, -⟩ := h
    exact ⟨g, g1, g2, g3, g4, g5, g6, d, a, b, c⟩

end IGBlueprint.Lib.N72_9FinHit
