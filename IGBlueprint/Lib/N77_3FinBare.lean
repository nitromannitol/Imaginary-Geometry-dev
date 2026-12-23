import IGBlueprint.Lib.N77_3FinBack
import IGBlueprint.Lib.N77_3FinFirstTwo

/-!
# Node 77.3: the chord without weights and the chord of a subdomain with two gaps

For an embedding `h` of the half-plane which is real off a gap on each side, the chord without weights and the image of
this chord under `h` have the same null events of paths inside the image (`two_fwd`, `two_back`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib.N13_2Fin
open IGBlueprint.Lib.N6_4Fin (Incl trace_map_on cpt_half fl sw fl_fl fl_cont fl_closed chordal_sw rl)
open IGBlueprint.Lib.N7_3Fin (Emb realPt_inj realPt_mem realPt_not_half closed_cases sign_sq)
open IGBlueprint.Lib.N5_3Fin (Good)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {F : SphereMap} {a b : ℝ}

theorem bare_ok : Word.bare.legal := ⟨N1_3.ordered_bare, fun s r _ => by rw [cum_bare]; norm_num⟩

theorem bare_sw (s : Side) : sw s .bare = .bare := by cases s <;> rfl

theorem bare_mark {x : ℝ} : x ∈ Word.bare.marks ↔ x = 0 := by rw [N7_1H.mem_marks]; simp [Word.bare]

/-- The chord without weights is symmetric. -/
theorem bare_fl (hk : ordinary k) (s : Side) :
    (chordal k .bare).map (fun c => c.map (fl s)) = chordal k .bare := by
  have h := chordal_sw hk.1 (w := .bare) N1_3.ordered_bare s
  rw [bare_sw] at h
  exact h.symm

theorem ae_fl (hk : ordinary k) (s : Side) {P : Curve → Prop} (h : ∀ᵐ c ∂chordal k .bare, P c) :
    ∀ᵐ c ∂chordal k .bare, P (c.map (fl s)) := by
  rw [← bare_fl hk s] at h
  exact ae_of_ae_map (N17_2Chart.continuous_mapCurve (fl_cont s)).measurable.aemeasurable h

theorem bare_good (hk : ordinary k) : ∀ᵐ c ∂chordal k .bare, Good c := N5_3Fin.legal_good hk bare_ok

/-- The image under an inclusion. -/
theorem side_fwd (hk : ordinary k) {T : ℝ ≃o ℝ} (hF : Inc s F T a b) {P : Curve → Prop}
    (h : ∀ᵐ c ∂chordal k .bare, P c) : ∀ᵐ c ∂chordal k .bare, P (c.map F) :=
  ae_of_ae_map (N14_1.aemeasurable_map_chordal hk.1 N1_3.ordered_bare hF.emb.cont)
    ((one_ac hk hF.emb hF.incl.apos hF.incl.ab hF.fix fun y hy => ⟨_, hF.real y hy⟩).ae_le h)

theorem map_fl_fl {c : Curve} (hc : c.trace ⊆ closure half) (s : Side) : (c.map (fl s)).map (fl s) = c := by
  rw [N17_2Chart.map_map cpt_half cpt_half hc (fl_cont s).continuousOn (fl_closed s) (fl_cont s).continuousOn]
  refine (N17_2Chart.map_congr (g := id) hc fun z _ => fl_fl s z).trans (N1_1.map_id c)

/-- **The converse, for one gap.** -/
theorem side_back (hk : ordinary k) {T : ℝ ≃o ℝ} (hF : Inc s F T a b) {P : Curve → Prop}
    (h : ∀ᵐ c ∂chordal k .bare, P (c.map F)) :
    ∀ᵐ c ∂chordal k .bare, c.trace ⊆ F '' (closure half \ {p | ∃ y, a ≤ s.opp.sign * y ∧ p = realPt y}) → P c := by
  have hσ : s.opp.sign * s.opp.sign = 1 := sign_sq _
  have hI := hF.incl
  have hcF := hF.emb.cont
  have hS : Same k (fl s ∘ F ∘ fl s) a b .bare .bare := by
    obtain ⟨T', h0, hT'⟩ := exists_boundary hI
    intro x hx
    have e1 : rl (fl s ∘ F ∘ fl s) x = T' x := by unfold rl; rw [hT' x hx]; rfl
    rw [e1, bare_mark, bare_mark]
    refine ⟨⟨fun h => by rw [h, h0], fun h => T'.injective (h.trans h0.symm)⟩, fun hx0 => ?_⟩
    obtain ⟨e, he⟩ : ∃ e : Side, x ∈ e.ray := by
      rcases lt_or_gt_of_ne hx0 with h4 | h4
      · exact ⟨.left, by show 0 < Side.left.sign * x; simp [Side.sign, h4]⟩
      · exact ⟨.right, by show 0 < Side.right.sign * x; simpa [Side.sign] using h4⟩
    have he' : T' x ∈ e.ray := by
      cases e
      · have h5 : 0 < Side.left.sign * x := he
        show 0 < Side.left.sign * T' x
        simp only [Side.sign, neg_one_mul] at h5 ⊢
        have := T'.strictMono (show x < 0 by linarith); rw [h0] at this; linarith
      · have h5 : 0 < Side.right.sign * x := he
        show 0 < Side.right.sign * T' x
        simp only [Side.sign, one_mul] at h5 ⊢
        have := T'.strictMono h5; rwa [h0] at this
    rw [heights_cum N1_3.ordered_bare he (by rwa [bare_mark]),
      heights_cum N1_3.ordered_bare he' (by rw [bare_mark]; exact fun h => hx0 (T'.injective (h.trans h0.symm))),
      cum_bare, cum_bare]
  have e0 : fl s ∘ fl s ∘ F ∘ fl s = F ∘ fl s := by
    funext x; simp only [Function.comp_apply]; rw [fl_fl]
  have h1 : ∀ᵐ c ∂chordal k .bare, P ((c.map (fl s ∘ F ∘ fl s)).map (fl s)) := by
    filter_upwards [ae_fl hk s h, bare_good hk] with c h2 h3
    have hc := h3.2.2.2
    rwa [N17_2Chart.map_map cpt_half isCompact_univ hc hI.cont (mapsTo_univ _ _) (fl_cont s).continuousOn, e0,
      ← N17_2Chart.map_map cpt_half cpt_half hc (fl_cont s).continuousOn (fl_closed s) hcF]
  have h2 := ae_fl hk s (stage_back hk hI bare_ok bare_ok hS (P := fun c => P (c.map (fl s))) h1)
  filter_upwards [h2, bare_good hk] with c h3 h4 h5
  have hc := h4.2.2.2
  rw [map_fl_fl hc] at h3
  refine h3 ?_
  rw [trace_fl hc]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨z, hz, rfl⟩ := h5 hp
  refine ⟨fl s z, ⟨fl_closed s hz.1, ?_⟩, by simp only [Function.comp_apply]; rw [fl_fl]⟩
  rintro ⟨x, hx, e⟩
  refine hz.2 ⟨s.opp.sign * x, ?_, ?_⟩
  · rw [← mul_assoc, hσ, one_mul]; exact hx
  · rw [← fl_realO, e, fl_fl]

theorem map_factor {q g h : SphereMap} (hq : Emb q) (hg : Emb g) (hqg : ∀ z ∈ closure half, q (g z) = h z) {c : Curve}
    (hc : c.trace ⊆ closure half) : (c.map g).map q = c.map h := by
  rw [N17_2Chart.map_map cpt_half cpt_half hc hg.cont hg.maps hq.cont]
  exact N17_2Chart.map_congr hc fun z hz => hqg z hz

section Two

variable {h : SphereMap} {α β : Side → ℝ}

/-- **The image under an embedding with a gap on each side.** -/
theorem two_fwd (hk : ordinary k) (hh : Emb h) (h0 : h (pt 0) = pt 0) (ha : ∀ s, 0 < α s) (hab : ∀ s, α s < β s)
    (hr : ∀ s : Side, ∀ x : ℝ, 0 < x → x ∉ Icc (α s) (β s) → ∃ t, h (realPt (s.sign * x)) = realPt t)
    (hgap : ∀ s : Side, ∃ x : ℝ, 0 < x ∧ h (realPt (s.sign * x)) ∈ half) {P : Curve → Prop}
    (hP : ∀ᵐ c ∂chordal k .bare, P c) : ∀ᵐ c ∂chordal k .bare, P (c.map h) := by
  obtain ⟨q, g, T, U, a₁, b₁, a₂, b₂, hT, hU, hqg⟩ := two_inc hh h0 ha hab hr hgap
  filter_upwards [side_fwd hk hU (side_fwd hk hT hP), bare_good hk] with c h1 h2
  rwa [map_factor hT.emb hU.emb hqg h2.2.2.2] at h1

/-- **The converse, for paths whose interior is in the image of the open half-plane.** -/
theorem two_back (hk : ordinary k) (hh : Emb h) (h0 : h (pt 0) = pt 0) (ha : ∀ s, 0 < α s) (hab : ∀ s, α s < β s)
    (hr : ∀ s : Side, ∀ x : ℝ, 0 < x → x ∉ Icc (α s) (β s) → ∃ t, h (realPt (s.sign * x)) = realPt t)
    (hgap : ∀ s : Side, ∃ x : ℝ, 0 < x ∧ h (realPt (s.sign * x)) ∈ half) {P : Curve → Prop}
    (hP : ∀ᵐ c ∂chordal k .bare, P (c.map h)) :
    ∀ᵐ c ∂chordal k .bare, c.trace ⊆ h '' (half ∪ {pt 0, pole}) → P c := by
  obtain ⟨q, g, T, U, a₁, b₁, a₂, b₂, hT, hU, hqg⟩ := two_inc hh h0 ha hab hr hgap
  have hq := hT.emb
  have hg := hU.emb
  have hsub : ∀ {e : Side} {a : ℝ}, 0 < a →
      half ∪ {pt 0, pole} ⊆ closure half \ {p | ∃ y, a ≤ e.sign * y ∧ p = realPt y} := by
    rintro e a ha p (hp | rfl | rfl)
    · exact ⟨subset_closure hp, fun ⟨y, _, e⟩ => realPt_not_half y (e ▸ hp)⟩
    · refine ⟨N17_2Chart.pt_zero_mem, fun ⟨y, hy, e⟩ => ?_⟩
      rw [← N7_3Fin.realPt_zero] at e
      rw [← realPt_inj e, mul_zero] at hy
      linarith
    · exact ⟨N17_2Chart.pole_mem, fun ⟨y, _, e⟩ => OnePoint.coe_ne_infty _ e.symm⟩
  have hin : ∀ {f : SphereMap}, Emb f → f (pt 0) = pt 0 → f '' (half ∪ {pt 0, pole}) ⊆ half ∪ {pt 0, pole} := by
    rintro f hf f0 _ ⟨p, hp | rfl | rfl, rfl⟩
    · exact .inl (hf.up hp)
    · exact .inr (.inl f0)
    · exact .inr (.inr hf.inf)
  have hC : (half ∪ {pt 0, pole} : Set Sph) ⊆ closure half := fun p hp => (hsub (e := .left) one_pos hp).1
  have h1 : ∀ᵐ c ∂chordal k .bare, P ((c.map g).map q) := by
    filter_upwards [hP, bare_good hk] with c h1 h2
    rwa [map_factor hq hg hqg h2.2.2.2]
  have h2 := side_back hk hU (P := fun c => P (c.map q)) h1
  have h3 := side_back hk hT (P := fun c => c.trace ⊆ h '' (half ∪ {pt 0, pole}) → P c) (by
    filter_upwards [h2, bare_good hk] with d h3 h4 h5
    refine h3 fun p hp => ?_
    have h6 := h5 (by rw [trace_map_on cpt_half h4.2.2.2 hq.cont]; exact ⟨p, hp, rfl⟩)
    obtain ⟨z, hz, e⟩ := h6
    rw [← hqg z (hC hz)] at e
    rw [← hq.inj (hg.maps (hC hz)) (h4.2.2.2 hp) e]
    exact ⟨z, hsub hU.incl.apos hz, rfl⟩)
  filter_upwards [h3] with c h4 h5
  refine h4 (fun p hp => ?_) h5
  obtain ⟨z, hz, rfl⟩ := h5 hp
  rw [← hqg z (hC hz)]
  exact ⟨g z, hsub hT.incl.apos (hin hg hU.fix ⟨z, hz, rfl⟩), rfl⟩

end Two

end IGBlueprint.Lib.N77_3Fin.Sup
