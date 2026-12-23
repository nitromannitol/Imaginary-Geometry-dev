import IGBlueprint.Lib.N37_4FinCrdAll
import IGBlueprint.Lib.N37_4FinCrdMid

/-!
# Node 37.4: `ChordStep`

`Two.closing`: a ray which visits a face inside the domain leaves it. `Two.resp_ends`: the response is the path up to the closing.
`Twin.reads`: the second line of the plane reads the second ray. `room_closure`: between the opening and the closing the line is in the closed
lens. `chord_eq`: the chordal path of the field in the lens is the path of the ray through the face. `chordStep`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Prop
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_6Fin Ray

variable {U V : Window} {a q B : Ray} {T s t σ σ₀ b s₀ s₁ t₀ t₁ : ℝ} {e : PlaneRay} {v u : ℝ × ℝ} {d : SlitFace} {p : Seed} {l : Lens} {θ φ : ℝ} {M : ℤ}
  {h : Fld U} {g : PlaneField}

namespace Two
variable (H : Two U a q)
include H

/-- **A ray which visits a face inside the domain leaves it.** -/
theorem closing (hd : d.valid p U a) (hi : insideCompactly d.C U) (he : Enters U q d.C) (hv : d.closes = some v) : ∃ σ, Hit U a q v σ := by
  by_contra! hc
  obtain ⟨t₀, ht₀⟩ := he
  obtain ⟨T, hT, hoff⟩ := H.esc _ hi.2 hi.1
  have ht := (H.visit_iff hd).1 ⟨subset_closure ht₀, ((H.face_iff hd).1 ht₀).1⟩
  have hm : max T t₀ ∈ Alive U q := live_max hT ht.1
  obtain ⟨t', ht', h1⟩ := H.later hm
  obtain ⟨x, hx, h2⟩ := H.off h1 ht'
  have hxA := N28_2Fin.low_alive ht' hx.2.le
  have h3 : posAt U q x ∈ points d.C := by
    refine (H.closed_iff hd hv hxA).2 ⟨h2, fun u hu => ?_, fun σ _ => hc σ⟩
    obtain ⟨σ, h4, h5⟩ := ht.2.1 u hu
    exact ⟨σ, h4.trans_lt ((le_max_right _ _).trans_lt hx.1), h5⟩
  exact hoff x hxA ((le_max_left _ _).trans_lt hx.1) (subset_closure h3)

/-- **The response ends with the path to the closing.** -/
theorem resp_ends (hd : d.valid p U a) (hv : d.closes = some v) (hh : Hit U a q v σ) :
    (resp U q d.C).endsAt (Ray.betweenCuts U q (entry U q d.C) σ) := by
  have hl := (H.leaves_iff hd).2 ⟨v, hv, σ, hh⟩
  have hu : ∀ n, upto U q d.C n = σ := fun n => by
    have : upto U q d.C n = sSup (Ray.visitTimes U q d.C) := ite_eq_left hl
    rw [this, (H.greatest hd hv hh).csSup_eq]
  have h1 : ∀ i, (resp U q d.C).pieces i = Ray.betweenCuts U q (entry U q d.C) σ := fun i => by
    show Ray.betweenCuts U q _ (upto U q d.C i) = _
    rw [hu]
  refine ⟨decide_eq_true hl, ⟨0, by rw [h1]; exact prefix_refl _⟩, ?_⟩
  rintro c ⟨i, hi⟩
  rwa [h1] at hi

/-- The opening of a face without an opening pinch. -/
theorem entry_none (hd : d.valid p U a) (ho : d.opens = none) (hv : d.closes = some v) (hh : Hit U a q v σ) : entry U q d.C = none := by
  refine ite_eq_right fun ⟨m, hm⟩ => ?_
  have h1 : min (m - 1) σ ∈ Ray.visitTimes U q d.C := (H.visit_iff hd).2 ⟨N28_2Fin.low_alive hh.1 (mem_Iic.2 (min_le_right _ _)), fun u hu => by simp [ho] at hu, fun v' hv' σ' hσ' hh' => by
    obtain rfl := Option.some.inj (hv.symm.trans hv')
    exact absurd (H.hit_unique hh' hh) (hσ'.trans_le (min_le_right _ _)).ne⟩
  linarith [hm h1, min_le_left (m - 1) σ]

/-- The opening of a face with an opening pinch. -/
theorem entry_some (hd : d.valid p U a) (ho : d.opens = some u) (hv : d.closes = some v) (hh : Hit U a q v σ) (h0 : Hit U a q u σ₀)
    (hlt : σ₀ < σ) : entry U q d.C = some σ₀ := by
  have h1 : IsLeast (Ray.visitTimes U q d.C) σ₀ := by
    refine ⟨(H.visit_iff hd).2 ⟨h0.1, fun u' hu' => ?_, fun v' hv' σ' hσ' hh' => ?_⟩, fun t ht => ?_⟩
    · obtain rfl := Option.some.inj (ho.symm.trans hu')
      exact ⟨σ₀, le_rfl, h0⟩
    · obtain rfl := Option.some.inj (hv.symm.trans hv')
      exact absurd (H.hit_unique hh' hh) (hσ'.trans hlt).ne
    · obtain ⟨σ', h2, h3⟩ := ((H.visit_iff hd).1 ht).2.1 u ho
      rwa [H.hit_unique h0 h3]
  exact (ite_eq_left h1.bddBelow).trans (congrArg some h1.csInf_eq)

/-- **The times in the face are dense between the opening and the closing.** -/
theorem dense_face (hd : d.valid p U a) (hv : d.closes = some v) (hh : Hit U a q v σ) (hb : b < σ)
    (ho : ∀ u, d.opens = some u → ∃ σ' ≤ b, Hit U a q u σ') : Icc b σ ⊆ closure {t | t ≤ σ ∧ posAt U q t ∈ points d.C} := by
  rw [← closure_Ioo hb.ne]
  refine closure_minimal (fun t ht => Metric.mem_closure_iff.2 fun ε hε => ?_) isClosed_closure
  have h1 : t < min σ (t + ε) := lt_min ht.2 (by linarith)
  obtain ⟨x, hx, h2⟩ := H.off h1 (N28_2Fin.low_alive hh.1 (mem_Iic.2 (min_le_left _ _)))
  have hxσ : x < σ := hx.2.trans_le (min_le_left _ _)
  refine ⟨x, ⟨hxσ.le, (H.closed_iff hd hv (N28_2Fin.low_alive hh.1 hxσ.le)).2 ⟨h2, fun u hu => ?_, fun σ' hσ' hh' => ?_⟩⟩, ?_⟩
  · obtain ⟨σ', h3, h4⟩ := ho u hu
    exact ⟨σ', h3.trans_lt (ht.1.trans hx.1), h4⟩
  · exact absurd (H.hit_unique hh' hh) (hσ'.trans_lt hxσ).ne
  · have h3 := hx.2.trans_le (min_le_right _ _)
    rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.2 hx.1)]; linarith

end Two

/-! ### The line of the second ray -/

/-- **The second line of the plane reads the second ray.** -/
theorem reads (w : Twin p θ φ h a q V e B g M) (hσ : σ ∈ Alive U q) (hV : ∀ u ≤ σ, cexp (logPath U q u) ∈ points V) :
    ∀ t ≤ σ, logPath U q t = (sheets p φ B 0).pos t + tn M := by
  have h0 : around U 0 = U := N25_6Fin.around_zero U
  have hc := w.snd σ (by rw [h0]; exact hσ) (by
    intro u hu; rw [h0]
    show cexp (deck 0 (logPath U q u)) ∈ _
    rw [N29_5Fin.exp_deck]; exact hV u hu)
  rw [h0] at hc
  intro t ht
  have h1 : (sheets p φ B 0).pos t = deck 0 (logPath U q t) - tn M := hc.pos t ht
  rw [h1]
  simp [deck]

/-- **A point of the line over a lens is in the lens.** -/
theorem lift_room (w : Twin p θ φ h a q V e B g M) (hA : Apart p θ φ e.sequence B) {L : Lens} (hL : L.based p θ e.sequence)
    (ht : cexp ((sheets p φ B 0).pos t) ∈ L.physical) : (sheets p φ B 0).pos t ∈ points L.dom := by
  obtain ⟨e₂, hf₂, rfl, hP⟩ := hA
  have hP := hP e w.fine rfl
  have hf := w.fine.line
  have hg : ProperLine (deck 1 ∘ e.tipLog) := Ln.line' ⟨w.fine, w.below⟩
  rw [sheet_zero hf₂ p φ] at ht ⊢
  have hbij := bijOn_gap hf w.below
  have hsub : points L.dom ⊆ Gap e.tipLog (deck 1 ∘ e.tipLog) := by
    obtain ⟨z, -, hz⟩ := hL.1.2.1
    rw [gap_sheets w.fine] at hz
    rw [hz]; exact connectedComponentIn_subset _ _
  obtain ⟨y, hy, he⟩ := ht
  have he : cexp y = cexp (e₂.tipLog t) := he
  have hs := hbij.mapsTo (hsub hy)
  rw [he] at hs
  have h1 : e₂.tipLog t ∈ Gap e.tipLog (deck 1 ∘ e.tipLog) := by
    refine gap_of hf hg hf₂.line hP.below.1 hP.below.2 ?_ ?_
    · rintro ⟨x, hx⟩
      exact hs (Or.inr ⟨_, ⟨x, rfl⟩, by rw [hx]⟩)
    · rintro ⟨x, hx⟩
      exact hs (Or.inr ⟨_, ⟨x, rfl⟩, by rw [← hx, Function.comp_apply, N29_5Fin.exp_deck]⟩)
  rw [← hbij.injOn (hsub hy) h1 he]; exact hy

end IGBlueprint.Lib.N37_4Fin
