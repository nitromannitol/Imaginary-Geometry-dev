import IGBlueprint.Lib.N79_1RulCalNea
import IGBlueprint.Lib.N79_1RulStyOne

/-!
# Node 79.1: the local calibration for the lines which land and for the lines which stop

`Run`: a graph line or a stopped line with the geometry of a graph. `calRun_of_near`: `CalNear` gives the local calibration for both. A graph line is stopped
after the time in question.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1RulStn

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1RulOrd IGBlueprint.Lib.N79_1RulSty
open IGBlueprint.Lib.N79_1RulCal (CalNear)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N79_1Cross (ext value_pt)

/-- A line which lands, or a stopped line with the geometry of a graph. -/
def Run (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) : Prop := I.graphAt p h s A ∨ Strand p I h s A

/-- What all lines have. -/
theorem Run.facts {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool} {A : Curve} (hI : 0 < I.modulus) (r : Run p I h s A) :
    A.Simple ∧ I.follows p h s A ∧ ∃ m : ℝ, Graph m A (value (I.start s)) := by
  rcases r with r | r
  · exact ⟨r.1, r.2.2.2.2.2, _, graph_of hI r⟩
  · obtain ⟨m, -, g⟩ := r.2
    exact ⟨r.1.1, r.1.2.2.2.2, m, g⟩

/-- **Calibration, local form, for all lines.** On every local ray of `follows` a line which lands or stops has near each time the turn of the ray of the field. -/
def CalRun : Prop := InGood fun p I => ∀ (s : Bool) (c z : ℂ) (δ η ε : ℝ), z ∈ ball c δ → δ < η → η < ε → 2 * ε < π →
  ball c ε ⊆ I.openStrip → ∀ F : WPField (sd p.q).r → PlaneRay, PlaneVersion (sd p.q) F →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Fld I.window) (G : Ω → PlaneField),
    Beside p I (win (ball c η)) P h G →
    ∀ᵐ ω ∂P, ∀ A : Curve, Run p I (h ω) s A → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      (A.part a b).subarc (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z (h ω)) →
      ∀ i : ℤ, Turned F (AnnularCut.pathAngle p s) z (G ω) i → ∀ f : ℝ → ℝ, ContinuousOn f (Ioo a b) → StrictMonoOn f (Ioo a b) →
        (∀ u ∈ Ioo a b, N79_1Cross.ext A u = ln F (AnnularCut.pathAngle p s) z (G ω) (f u) ∧
          f u ≤ (ray F (AnnularCut.pathAngle p s) z (G ω)).exitTime (around (win (ball c δ)) z)) →
        ∀ t ∈ Ioo a b, ∀ᶠ e : ℝ × ℝ in 𝓝 (t, t), e.1 < e.2 →
          (full p s 0 A).arg e.1 e.2 = (lay F (AnnularCut.pathAngle p s) z (G ω) i).arg (f e.1) (f e.2)

/-- **The calibration of all lines from the one of the stopped lines.** -/
theorem calRun_of_near (hC : CalNear) : CalRun := by
  intro p hp hL I hI hs s c z δ η ε hz h1 h2 h3 hU F hF Ω _ P _ h G b
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hgl : P.map h = I.gaussian p := b.law.2
  have l2 : ∀ᵐ h ∂I.gaussian p, ∀ n : ℕ, 1/((n:ℝ)+1) < I.modulus → ∃ A, I.lineBefore p h s A ∧
      (∃ w, A.finish = pt w ∧ w.re = lev I n) ∧ A.firstTime (pt '' {z : ℂ | z.re = lev I n}) = 1 :=
    ae_all_iff.2 fun n => by
      by_cases hn : 1/((n:ℝ)+1) < I.modulus
      · exact ((hL I hI hs).2.1 s n hn).mono fun h hh _ => hh
      · exact Eventually.of_forall fun h h' => absurd h' hn
  have l3 := (hL I hI hs).2.2.1
  rw [← hgl] at l2 l3
  filter_upwards [hC p hp hL I hI hs s c z δ η ε hz h1 h2 h3 hU F hF Ω P h G b, ae_of_ae_map b.law.1 l2, ae_of_ae_map b.law.1 l3]
    with ω hc h4 h5 A hA a' b' ha hab hb hsub i hi f f1 f2 f3 t ht
  rcases hA with hA | hA
  swap
  · exact hc A hA a' b' ha hab hb hsub i hi f f1 f2 f3 t ht
  have GA := graph_of hM hA
  have hb0 : 0 < b' := ha.trans hab
  obtain ⟨n, hn, hlt⟩ := N79_1Rul.Loc.below_level hI hA (t := b') ⟨hb0.le, hb⟩
  obtain ⟨B, hB, hw, hB1⟩ := h4 n hn
  obtain ⟨T, hT, eB⟩ := h5 s B A hB hA
  have hstr : Strand p I (h ω) s B := ⟨hB, lev I n, sub_pos.2 hn, strand_of hM hB (sub_pos.2 hn) hw hB1⟩
  obtain ⟨m, -, GB⟩ := hstr.2
  have hbT : b' < T := by
    by_contra hcon
    have h6 := hlt T ⟨hT.1, not_lt.1 hcon⟩
    obtain ⟨w, hw, hwr⟩ := hw
    have h7 : A.run T = pt w := by rw [← hw, ← eB, N31_6.finish_part]
    rw [h7, value_pt, hwr] at h6
    exact lt_irrefl _ h6
  have hT0 : 0 < T := hb0.trans hbT
  have hrun : ∀ t ∈ Icc (0:ℝ) 1, ext B t = ext A (T * t) := fun t ht => by
    rw [Graph.ext_mid ht, Graph.ext_mid ⟨mul_nonneg hT.1 ht.1, (mul_le_of_le_one_left ht.1 hT.2).trans ht.2⟩, ← eB, N48_3Fin.part_run A hT ht]
  have hdiv : ∀ x, T * (x / T) = x := fun x => mul_div_cancel₀ _ hT0.ne'
  have hsub' : (B.part (a' / T) (b' / T)).subarc (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z (h ω)) := by
    rw [← eB, N50_2Fin.TailE.part_part A hT ⟨div_nonneg ha.le hT0.le, (div_le_one hT0).2 (hab.trans hbT).le⟩
      ⟨div_nonneg hb0.le hT0.le, (div_le_one hT0).2 hbT.le⟩, hdiv, hdiv]
    exact hsub
  have hmap : MapsTo (fun x => T * x) (Ioo (a' / T) (b' / T)) (Ioo a' b') := fun x hx =>
    ⟨by have := hx.1; rwa [div_lt_iff₀' hT0] at this, by have := hx.2; rwa [lt_div_iff₀' hT0] at this⟩
  have key := hc B hstr (a' / T) (b' / T) (div_pos ha hT0) (div_lt_div_of_pos_right hab hT0) ((div_lt_one hT0).2 hbT) hsub' i hi
    (fun x => f (T * x)) (f1.comp (by fun_prop) hmap) (fun x hx y hy hxy => f2 (hmap hx) (hmap hy) (mul_lt_mul_of_pos_left hxy hT0))
    (fun x hx => by
      have hx0 : 0 < x := (div_pos ha hT0).trans hx.1
      have hx1 : x < 1 := hx.2.trans ((div_lt_one hT0).2 hbT)
      rw [hrun x ⟨hx0.le, hx1.le⟩]
      exact f3 _ (hmap hx))
    (t / T) ⟨div_lt_div_of_pos_right ht.1 hT0, div_lt_div_of_pos_right ht.2 hT0⟩
  -- the clock of the stopped line
  set φ : ℝ → ℝ := fun t => min t 0 + T * max t 0 with hφ
  have p1 : ∀ t, 0 ≤ t → φ t = T * t := fun t ht => by simp only [hφ, min_eq_right ht, max_eq_left ht, zero_add]
  have p2 : ∀ t, t ≤ 0 → φ t = t := fun t ht => by simp only [hφ, min_eq_left ht, max_eq_right ht, mul_zero, add_zero]
  have hmono : StrictMono φ := fun x y hxy => by
    rcases le_total 0 x with hx | hx
    · rw [p1 x hx, p1 y (hx.trans hxy.le)]; exact mul_lt_mul_of_pos_left hxy hT0
    · rcases le_or_gt y 0 with hy | hy
      · rw [p2 x hx, p2 y hy]; exact hxy
      · rw [p2 x hx, p1 y hy.le]; exact hx.trans_lt (mul_pos hT0 hy)
  have hlim : Tendsto φ atBot atBot := tendsto_id.congr' (by filter_upwards [eventually_le_atBot 0] with t ht using (p2 t ht).symm)
  have hext : ∀ t ≤ 1, ext B t = ext A (φ t) := fun t ht => by
    rcases lt_or_ge t 0 with h0 | h0
    · rw [p2 t h0.le, Graph.ext_neg t h0, Graph.ext_neg t h0, GA.start, GB.start]
    · rw [p1 t h0]; exact hrun t ⟨h0, ht⟩
  have hd0 : ∀ g : ℝ → ℂ, deck 0 ∘ g = g := fun g => funext fun t => deck_zero _
  have hdc : Tendsto (fun e : ℝ × ℝ => (e.1 / T, e.2 / T)) (𝓝 (t, t)) (𝓝 (t / T, t / T)) :=
    (Continuous.tendsto (by fun_prop : Continuous fun e : ℝ × ℝ => (e.1 / T, e.2 / T)) (t, t))
  filter_upwards [hdc.eventually key, prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) (Ioo_mem_nhds ht.1 ht.2)] with e k1 k2 huv
  have hu0 : 0 ≤ e.1 / T := div_nonneg (ha.trans k2.1.1).le hT0.le
  have hv0 : 0 ≤ e.2 / T := div_nonneg (ha.trans k2.2.1).le hT0.le
  have k3 := k1 (div_lt_div_of_pos_right huv hT0)
  simp only [hdiv] at k3
  rw [← k3]
  show logSecants univ (ext A) e.1 e.2 = logSecants univ (ext B) (e.1 / T) (e.2 / T)
  rw [secants_clock GA.proper GB.proper (by fun_prop) hmono hlim hext (div_lt_div_of_pos_right huv hT0) ((div_le_one hT0).2 (k2.2.2.trans hbT).le),
    p1 _ hu0, p1 _ hv0, hdiv, hdiv]

end IGBlueprint.Lib.N79_1RulStn
