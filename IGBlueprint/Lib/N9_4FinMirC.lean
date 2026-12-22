import IGBlueprint.Lib.N9_4FinMirB
import IGBlueprint.Lib.ExtYuFlip
import IGBlueprint.Lib.N6_5FinRev

/-!
# Node 9.4: mirrored values of a pass

`val_mir`: the value of a pass along the other side from the mirrored state is the value of the pass.
`inc_mir`: the pocket of the mirrored arc is the mirrored pocket. `W_mir`: the truncated means of the
double pass along the other side are the means of the mirrored test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N1_1 (iso_mirror reflStage)
open IGBlueprint.Lib.N3_2 (BankMap fillChart fill_at fill_cont mapsTo_mirror)
open IGBlueprint.Lib.N7_3Fin (Fit Facts Trav Walk side1_incident)
open IGBlueprint.Lib.N8_4Fin (mir mir_mir mirE mirror_real swap_twice)
open IGBlueprint.Lib.ExtYu (flip flip_ofChord bank_flip mem_opp_physical)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {u : Wall}

/-! ### The arc of a finished pass -/

theorem tip_of (hk : ordinary k) {x : St} {c : Curve} (hx : Inv k s u x) (hE : N8_1Fin.Ends s x c) :
    ∃ θ Θ B, Tip s c θ Θ B ∧ Ok k s u θ B x := by
  rcases hE with ⟨-, a, ha, hl, rfl⟩ | ⟨h1, h2, rfl⟩
  · obtain ⟨θ, Θ, B, h3, h4⟩ := tip_active k ha hl
    exact ⟨θ, Θ, B, h3, h4 _ _ hx⟩
  · obtain ⟨θ, Θ, B, h3, h4⟩ := tip_ray hk s
    exact ⟨θ, Θ, B, h3, h4 _ _ hx h1 h2⟩

theorem arc_facts (hk : ordinary k) {x : St} {c : Curve} (hx : Inv k s u x) (hE : N8_1Fin.Ends s x c) :
    Walk s (arcOf x c) ∧ (arcOf x c).Simple ∧ (arcOf x c).finish = pole := by
  obtain ⟨θ, Θ, B, hT, -⟩ := tip_of hk hx hE
  obtain ⟨h1, h2, h3, -⟩ := hx.trav.ext hT.last.walk hT.last.simple
  exact ⟨h2, h1, h3.trans (by rw [hT.last.fin]; exact hx.trav.emb.inf)⟩

theorem rem_valid (hk : ordinary k) {x : St} {c : Curve} (hx : Inv k s u x) (hE : N8_1Fin.Ends s x c)
    (h : ∃ h, (upPass k s u h).arc = arcOf x c) : (remOf s u (arcOf x c)).valid := by
  obtain ⟨h, hh⟩ := h
  obtain ⟨θ, Θ, B, hT, ho⟩ := tip_of hk hx hE
  obtain ⟨J, hJ⟩ := ho.jump
  obtain ⟨-, -, -, -, -, h6, -⟩ :=
    N7_3Fin.pass_end (p := upPass k s u h) hk.1 hx.trav hT.last hh hJ ho.hgt ho.low
  have := h6.1
  rw [remOf_eq] at this
  show (remOf s u (arcOf x c)).valid
  rw [← hh]
  exact this

/-! ### Values -/

/-- **The values are mirrored.** -/
theorem val_mir (hk : ordinary k) {Φ Φ' : Curve → ℝ≥0∞} {G : Curve → Prop}
    (hΦ : ∀ x c, Inv k s u x → N8_1Fin.Ends s x c → G (arcOf x c) → Φ' (mir (arcOf x c)) = Φ (arcOf x c))
    (n : ℕ) : ∀ {x : St}, Inv k s u x → gd k s Φ G (fun _ => True) n x →
      val k s.opp Φ' n (mS x) = val k s Φ n x := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro x hx hg
    by_cases hr : x.2.1.ready
    · have hr' : (mS x).2.1.ready := ready_swap.2 hr
      have hch : chordal k (mS x).2.1 = (chordal k x.2.1).map mirE := N15_3.chordal_swap hk.1 hr.1
      rw [val, val, ite_eq_left hr', ite_eq_left hr, hch, lintegral_map_equiv]
      refine lintegral_congr_ae ?_
      filter_upwards [stage_mir hk hr fun r hr' => hx.hgt.cum_opp hk hx.ord hr', (hg.2.1 hr).2]
        with c ⟨p1, f1, p2, f2, S⟩ h2
      show outS Φ' (val k s.opp Φ' n) (mS x) (rdr k x.2.1.swap (mir c)) =
        outS Φ (val k s Φ n) x (rdr k x.2.1 c)
      set a := rdr k x.2.1 c with ha
      set b := rdr k x.2.1.swap (mir c) with hb
      have hl : b.life = a.life := S.1
      have hp : b.path = mir a.path := by rw [p2, p1]
      unfold outS
      rw [hl]
      by_cases hlt : a.life = ⊤
      · have hE : N8_1Fin.Ends s x a.path := Or.inl ⟨hr, a, f1, hlt, rfl⟩
        rw [ite_eq_left hlt, ite_eq_left hlt, hp, arc_mir hx.trav.tip f1.walk.start f1.walk.sub]
        exact hΦ x _ hx hE (h2.1 hlt)
      · rw [ite_eq_right hlt, ite_eq_right hlt, act_mir hx.trav.tip f1 f2 S hp hlt]
        exact ih (inv_act hx f1 hlt) (h2.2 hlt)
    · have hr' : ¬ (mS x).2.1.ready := fun h => hr (ready_swap.1 h)
      rw [val, val, ite_eq_right hr', ite_eq_right hr]
      by_cases hE : sit s x.2.1 = ∅
      · have hE' : sit s.opp (mS x).2.1 = ∅ := (sit_swap_empty s).2 hE
        have hw := (N7_3Fin.last_alongRay s).walk
        rw [ite_eq_left hE', ite_eq_left hE, ← mir_ray, arc_mir hx.trav.tip hw.start hw.sub]
        exact hΦ x _ hx (Or.inr ⟨hr, hE, rfl⟩) ((hg.2.2 hr).1 hE)
      · have hE' : ¬ sit s.opp (mS x).2.1 = ∅ := fun h => hE ((sit_swap_empty s).1 h)
        rw [ite_eq_right hE', ite_eq_right hE, con_mir hx.trav.tip hx.ord]
        exact ih (inv_con hk hx hr hE).2 ((hg.2.2 hr).2 hE)

/-! ### Mirrored pockets -/

theorem inc_mir {c : Curve} {x : ℝ} {p : Pocket} (h : N9_8.ispec c x p) :
    N9_8.ispec (mir c) (-x) (flip p) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨flip_ofChord h1, ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine (bank_flip p p.side).2 ?_
    rw [mirror_real, neg_neg]
    exact h2
  · show mirror (p.chart (mirror (realPt p.side.opp.sign))) = realPt (-x)
    rw [mirror_real, oppsign, neg_neg, h3, mirror_real]
  · show mirror (p.chart (mirror z)) = pole
    rw [h4 _ fun hm => hz (by simpa [N1_1.mirror_mirror] using mapsTo_mirror hm)]
    rfl
  · show -p.arg (ExtYu.nu z) = 0
    rw [h5 _ fun hm => hz ?_, neg_zero]
    have : 0 < (ExtYu.nu z).im := hm
    rwa [ExtYu.nu_im] at this

theorem inc_chart {c : Curve} {x : ℝ} (h : N9_8.ispec c x (incident c x)) :
    EqOn (incident (mir c) (-x)).chart (mirror ∘ (incident c x).chart ∘ mirror) (closure half) :=
  N6_6.ispec_chart_eq (N9_8.incident_spec ⟨_, inc_mir h⟩) (inc_mir h)

theorem inc_real {c : Curve} {x : ℝ} (h : N9_8.ispec c x (incident c x)) (y : ℝ) :
    (incident (mir c) (-x)).chart (realPt (-y)) = mirror ((incident c x).chart (realPt y)) := by
  rw [inc_chart h (N7_3Fin.realPt_mem _)]
  show mirror ((incident c x).chart (mirror (realPt (-y)))) = _
  rw [mirror_real, neg_neg]

theorem inc_at {c : Curve} {x : ℝ} (h : N9_8.ispec c x (incident c x)) (y : ℝ) :
    (incident (mir c) (-x)).atReal (-y) = -(incident c x).atReal y := by
  unfold Pocket.atReal
  rw [inc_real h, ExtYu.value_mirror, ExtYu.nu_re]

/-- What is known of the finished arcs. -/
theorem arc_spec {A : Curve} (h : Walk s A ∧ A.Simple ∧ A.finish = pole) :
    N9_8.ispec A s.opp.sign (incident A s.opp.sign) ∧ N7_3Fin.Side1 s A (incident A s.opp.sign) :=
  side1_incident h.1 h.2.1 h.2.2

theorem remOf_mir {A : Curve} (h : N9_8.ispec A s.opp.sign (incident A s.opp.sign)) :
    remOf s.opp u (mir A) = remOf s u A := by
  have e : s.opp.opp.sign = -s.opp.sign := oppsign _
  unfold remOf
  congr 1
  funext v
  refine propext (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  refine eventually_congr (.of_forall fun r => ?_)
  have h1 : ∀ a : ℝ, (incident (mir A) s.opp.opp.sign).chart (realPt (s.opp.sign * a)) =
      mirror ((incident A s.opp.sign).chart (realPt (s.sign * a))) := fun a => by
    rw [e, ← inc_real h, oppsign s, neg_mul]
  have h2 : |(incident (mir A) s.opp.opp.sign).atReal (s.opp.sign * r)| =
      |(incident A s.opp.sign).atReal (s.sign * r)| := by
    rw [e, show s.opp.sign * r = -(s.sign * r) by rw [oppsign s, neg_mul], inc_at h, abs_neg]
  have h3 : (∀ᶠ a in 𝓝 r, (incident (mir A) s.opp.opp.sign).chart (realPt (s.opp.sign * a)) ∈
      s.opp.physicalRay) ↔ ∀ᶠ a in 𝓝 r, (incident A s.opp.sign).chart (realPt (s.sign * a)) ∈
      s.physicalRay := eventually_congr (.of_forall fun a => by
    rw [h1, mem_opp_physical, N1_1.mirror_mirror])
  rw [h2]
  by_cases h4 : ∀ᶠ a in 𝓝 r, (incident A s.opp.sign).chart (realPt (s.sign * a)) ∈ s.physicalRay
  · rw [ite_eq_left h4, ite_eq_left (h3.2 h4)]
  · rw [ite_eq_right h4, ite_eq_right fun h5 => h4 (h3.1 h5)]

theorem mir_rev (c : Curve) : (mir c).rev = mir c.rev := ExtYu.mc_part c 1 0

/-- The payoffs of the second pass are mirrored. -/
theorem dnPay_mir (g : Curve → ℝ≥0∞) {A D : Curve} (h : Walk s A ∧ A.Simple ∧ A.finish = pole)
    (hD : D.trace ⊆ closure half) :
    dnPay (fun c => g (mir c)) s.opp (mir A) (mir D) = dnPay g s A D := by
  obtain ⟨h1, h2⟩ := arc_spec h
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hc : ContinuousOn (ret s A ∘ exchange) (closure half) :=
    h2.emb.cont.comp hex N17_2Raw.mapsTo_exchange
  have e : s.opp.opp.sign = -s.opp.sign := oppsign _
  have h3 : (mir D).map (ret s.opp (mir A) ∘ exchange) = mir (D.map (ret s A ∘ exchange)) := by
    rw [← mir_map hD hc]
    refine N17_2Chart.map_congr (mir_sub hD) fun z hz => ?_
    show (incident (mir A) s.opp.opp.sign).chart (exchange z) = _
    rw [e, inc_chart h1 (N17_2Raw.mapsTo_exchange hz)]
    show mirror (ret s A (mirror (exchange z))) = mirror (ret s A (exchange (mirror z)))
    rw [N6_5Fin.mirror_exchange]
  unfold dnPay
  rw [h3, mir_rev]
  exact congrArg g (mir_mir _)

theorem ini_mir (k : ℝ) (s : Side) (u : Wall) : ini k s.opp u = mS (ini k s u) := by
  refine Prod.ext ?_ (Prod.ext (passWord_opp k s u) ?_)
  · show Curve.const (pt 0) = mir (Curve.const (pt 0))
    rw [mir_const, N5_4.mirror_pt_zero]
  · show bk id = bk (mirror ∘ fillChart (bk id) ∘ mirror)
    refine bk_congr fun z hz => ?_
    show z = mirror (fillChart (bk id) (mirror z))
    rw [fill_bk continuousOn_id (mapsTo_mirror hz)]
    exact (N1_1.mirror_mirror z).symm

/-- **The truncated means of the two double passes.** -/
theorem W_mir (hk : ordinary k) (hD : Dbl k s u) {g : Curve → ℝ≥0∞} (hg : Continuous g) (n m : ℕ) :
    W k s.opp (fun c => g (mir c)) n m u = W k s g n m u := by
  unfold W
  rw [ini_mir]
  refine val_mir hk (fun x c hx hE hG => ?_) n (inv_ini hD.valid) (up_value hk hD hg n m).2
  have hA := arc_facts hk hx hE
  have hv := rem_valid hk hx hE hG.1
  unfold Ψ
  rw [remOf_mir (arc_spec hA).1, ini_mir]
  exact val_mir hk (fun y d hy hEd _ => dnPay_mir g hA (arc_sub hy (ends_walk hEd))) m
    (inv_ini (flip_valid hv)) hG.2

end IGBlueprint.Lib.N9_4Fin
