import IGBlueprint.Lib.N8_1FinTurn
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Updates

/-!
# Node 8.1: the payoffs of the two passes are continuous

`Ψ k s g u m A`: the value of the second pass, stopped after `m` pieces, given the arc `A` of the first
pass along `u`. `pay_up`: it converges when the wall moves and the arcs converge along the pieces of the
first pass.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (Trav Emb Walk Fit)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The state at the start of a pass. -/
def ini (k : ℝ) (s : Side) (u : Wall) : St := (.const (pt 0), passWord k s u, bk id)

/-- The chart of the retained region beyond the arc `A`. -/
def ret (s : Side) (A : Curve) : SphereMap := (incident A s.opp.sign).chart

/-- The pass data of an arc: only the arc matters for the remaining wall. -/
def remOf (s : Side) (u : Wall) (A : Curve) : Wall :=
  Classical.epsilon fun v : Wall => v.valid ∧ (∀ i, v.diff i ≠ 0) ∧
    (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), v.val r =
      if ∀ᶠ a in 𝓝 r, (incident A s.opp.sign).chart (realPt (s.sign*a)) ∈ s.physicalRay then
        u.val |(incident A s.opp.sign).atReal (s.sign*r)| else 0)

theorem remOf_eq (p : Pass) : p.remaining = remOf p.side p.data p.arc := rfl

/-- The payoff of the second pass. -/
def dnPay (g : Curve → ℝ≥0∞) (s : Side) (A D : Curve) : ℝ≥0∞ := g ((D.map (ret s A ∘ exchange)).rev)

/-- The value of the second pass given the arc of the first. -/
def Ψ (k : ℝ) (s : Side) (g : Curve → ℝ≥0∞) (m : ℕ) (u : Wall) (A : Curve) : ℝ≥0∞ :=
  val k s.opp (dnPay g s A) m (ini k s.opp (remOf s u A).flip)

/-- The arcs of the first pass from which the second pass is regular. -/
def GG (k : ℝ) (s : Side) (g : Curve → ℝ≥0∞) (m : ℕ) (u : Wall) (A : Curve) : Prop :=
  (∃ h, (upPass k s u h).arc = A) ∧
    gd k s.opp (dnPay g s A) (fun _ => True) (fun _ => True) m (ini k s.opp (remOf s u A).flip)

variable {k : ℝ} {s : Side}

theorem ch_ini (u : Wall) : EqOn (ch (ini k s u)) id (closure half) := fill_bk continuousOn_id

theorem inv_ini {u : Wall} (hu : u.valid) : Inv k s u (ini k s u) where
  trav := trav_congr (N7_3Fin.trav_id s) (ch_ini u)
  hgt := hgt_congr (N7_3Fin.hgt_begin hu) (ch_ini u)
  ord := N7_3Fin.passWord_ordered hu

theorem cv_ini {us : ℕ → Wall} {u : Wall} (h : Mov u us) : Cv s (fun j => ini k s (us j)) (ini k s u) := by
  obtain ⟨T, hT, hw⟩ := h.word k s
  refine ⟨tendsto_const_nhds, (CC.const continuousOn_id).congr (.of_forall fun j => ch_ini _) (ch_ini u),
    T, hT, hw, 0, by simp, ?_, ?_⟩
  · rw [ch_ini u (N7_3Fin.realPt_mem 0)]
    exact N7_3Fin.realPt_zero
  · filter_upwards [hT.2] with j hj
    rw [hj, ch_ini _ (N7_3Fin.realPt_mem 0)]
    exact N7_3Fin.realPt_zero

theorem ends_walk {x : St} {c : Curve} (h : Ends s x c) : Walk s c := by
  rcases h with ⟨-, a, ha, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact ha.walk
  · exact (N7_3Fin.last_alongRay s).walk

theorem arc_sub {u : Wall} {x : St} (hx : Inv k s u x) {c : Curve} (hc : Walk s c) :
    (arcOf x c).trace ⊆ closure half := by
  have h1 := N7_3Fin.map_facts hc.sub (ch_cont x)
  have h2 : x.1.finish = (c.map (ch x)).start := by rw [h1.1, hc.start, hx.trav.tip]
  unfold arcOf
  rw [show N3_2.fillChart x.2.2 = ch x from rfl, N7_3Fin.trace_join h2, h1.2.2]
  exact union_subset hx.trav.walk.sub ((image_mono hc.sub).trans hx.trav.emb.maps.image_subset)

/-- The payoffs of the second pass converge with the charts. -/
theorem pay_dn {g : Curve → ℝ≥0∞} (hg : Continuous g) {us : ℕ → Wall} {u : Wall} {A : ℕ → Curve}
    {a : Curve} (hA : ∀ j, Emb (ret s (A j))) (ha : Emb (ret s a))
    (hR : CC (fun j => ret s (A j)) (ret s a)) :
    Pay k s.opp us u (fun j => dnPay g s (A j)) (dnPay g s a) (fun _ _ => True) fun _ => True := by
  intro ns hns X x c hC hX hx hEX hEx _ _
  have hw := ends_walk hEx
  have h1 := arcOf_tendsto hC (fun j => (hX j).trav) hx.trav (tendsto_const_nhds (x := c)) (fun _ => hw) hw
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hcomp : ∀ {f : SphereMap}, Emb f → ContinuousOn (f ∘ exchange) (closure half) := fun hf =>
    hf.cont.comp hex N17_2Raw.mapsTo_exchange
  have h2 := ((hR.sub hns).comp (CC.const hex) (fun _ => N17_2Raw.mapsTo_exchange)
    N17_2Raw.mapsTo_exchange).map (fun j => hcomp (hA (ns j))) (hcomp ha) h1
    (fun j => arc_sub (hX j) hw) (arc_sub hx hw)
  exact ((hg.comp N17_2Rev.continuous_rev).tendsto _).comp h2

/-- **The payoffs of the first pass converge.** -/
theorem pay_up (hk : ordinary k) (hF : AeFit k s.opp) {g : Curve → ℝ≥0∞} (hg : Continuous g) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hgM : ∀ c, g c ≤ M) (m : ℕ) (us : ℕ → Wall) (u : Wall) :
    Pay k s us u (fun j => Ψ k s g m (us j)) (Ψ k s g m u) (fun j => GG k s g m (us j))
      (GG k s g m u) := by
  suffices key : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∀ (X : ℕ → St) (x : St) (c : Curve), Cv s X x →
      (∀ j, Inv k s (us (ns j)) (X j)) → Inv k s u x → (∀ j, Ends s (X j) c) → Ends s x c →
      (∀ j, GG k s g m (us (ns j)) (arcOf (X j) c)) → GG k s g m u (arcOf x c) →
      (∀ j, (X j).2.1.ready ↔ x.2.1.ready) →
      Tendsto (fun j => Ψ k s g m (us (ns j)) (arcOf (X j) c)) atTop (𝓝 (Ψ k s g m u (arcOf x c))) by
    intro ns hns X x c hC hX hx hEX hEx hGX hGx
    obtain ⟨T, hT, hw, -⟩ := id hC.word
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hw.and hT.2)
    have hsh : Tendsto (fun j => j + N) atTop atTop := tendsto_add_atTop_nat N
    refine (tendsto_add_atTop_iff_nat N).1 (key (fun j => ns (j + N)) (hns.comp hsh) _ x c (hC.sub hsh)
      (fun j => hX _) hx (fun j => hEX _) hEx (fun j => hGX _) hGx fun j => ?_)
    obtain ⟨h1, h2⟩ := hN (j + N) (Nat.le_add_left _ _)
    show (X (j + N)).2.1.ready ↔ _
    rw [h1]
    exact mvW_ready h2 hx.ord
  intro ns hns X x c hC hX hx hEX hEx hGX hGx hrd
  -- the chart beyond the last piece
  obtain ⟨θ, Θ, B, hT, oX, ox⟩ : ∃ θ Θ B, Tip s c θ Θ B ∧ (∀ j, Ok k s (us (ns j)) θ B (X j)) ∧
      Ok k s u θ B x := by
    rcases hEx with ⟨h1, a, ha, hl, rfl⟩ | ⟨h1, h2, rfl⟩
    · obtain ⟨θ, Θ, B, h3, h4⟩ := tip_active k ha hl
      exact ⟨θ, Θ, B, h3, fun j => h4 _ _ (hX j), h4 _ _ hx⟩
    · obtain ⟨θ, Θ, B, h3, h4⟩ := tip_ray hk s
      refine ⟨θ, Θ, B, h3, fun j => ?_, h4 _ _ hx h1 h2⟩
      rcases hEX j with ⟨h7, -⟩ | ⟨h5, h6, -⟩
      · exact absurd ((hrd j).1 h7) h1
      · exact h4 _ _ (hX j) h5 h6
  obtain ⟨⟨h, hh⟩, hgx⟩ := hGx
  choose hs' hgX using hGX
  choose hs hhs using hs'
  obtain ⟨r1, r2, -, -, r5, r6, r7, T, hTn, hrem⟩ := turn hk hT hC hX hx oX ox
    (p := upPass k s u h) (ps := fun j => upPass k s (us (ns j)) (hs j)) ⟨rfl, rfl, rfl, hh⟩
    fun j => ⟨rfl, rfl, rfl, hhs j⟩
  have e0 : (upPass k s u h).remaining = remOf s u (arcOf x c) := by rw [remOf_eq, hh]; rfl
  have e1 : ∀ j, (upPass k s (us (ns j)) (hs j)).remaining = remOf s (us (ns j)) (arcOf (X j) c) :=
    fun j => by rw [remOf_eq, hhs j]; rfl
  have c0 : (upPass k s u h).retained.chart = ret s (arcOf x c) := by
    unfold Pass.retained ret; rw [hh]; rfl
  have c1 : ∀ j, (upPass k s (us (ns j)) (hs j)).retained.chart = ret s (arcOf (X j) c) :=
    fun j => by unfold Pass.retained ret; rw [hhs j]; rfl
  rw [e0] at r1 hrem
  simp only [e1] at r2 hrem
  rw [c0] at r5 r7
  simp only [c1] at r6 r7
  exact val_lim hk hF hM m (pay_dn hg r6 r5 r7) (fun j D => hgM _)
    (cv_ini (mov_mvU r1 hTn.1 hTn.2 hrem).flip) (fun j => inv_ini (flip_valid (r2 j)))
    (inv_ini (flip_valid r1)) hgX hgx

end IGBlueprint.Lib.N8_1Fin
