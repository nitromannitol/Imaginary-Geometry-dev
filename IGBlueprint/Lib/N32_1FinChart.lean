import IGBlueprint.Lib.N31_6FinArm

/-!
# Node 32.1: two arcs which merge, read in charts

* `chart_sides`: two charts which straighten one line at the same time have the same sides nearby.
* `germ_of_mat`: a common tail gives common germs at the later times.
* `axis_arc`: near the origin the real axis of the chart is the arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N32_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {x y f : ℝ → ℂ} {z v w : ℂ} {s t : ℝ}

/-- The chart moved so that another point is the origin. -/
def mv (F : Flattening) (p : ℂ) : Flattening := ⟨F.F.trans (Homeomorph.addRight (-F.F p)), F.L⟩

theorem mv_apply (F : Flattening) (p q : ℂ) : (mv F p).F q = F.F q - F.F p := (sub_eq_add_neg _ _).symm

/-- A chart straightens the arc at the near times too. -/
theorem straight_mv {F : Flattening} (hF : F.straight (pass x) s) :
    ∀ᶠ r in 𝓝 s, (mv F (x r)).straight (pass x) r ∧ (F.F (x r)).im = 0 := by
  obtain ⟨h1, -, N, hN, hm, hr⟩ := hF
  filter_upwards [eventually_mem_nhds_iff.2 hN] with r hrN
  have h0 := hr r (mem_of_mem_nhds hrN)
  refine ⟨⟨⟨h1.1, fun p hp q hq hpq => ?_⟩, ?_, N, hrN, fun a ha b hb hab => ?_, fun a ha => ?_⟩, h0⟩
  · rw [mv_apply, mv_apply, sub_sub_sub_cancel_right]
    exact h1.2 p hp q hq hpq
  · show (mv F (x r)).F (x r) = 0
    rw [mv_apply, sub_self]
  · show ((mv F (x r)).F (x a)).re < ((mv F (x r)).F (x b)).re
    rw [mv_apply, mv_apply, Complex.sub_re, Complex.sub_re]
    exact sub_lt_sub_right (hm ha hb hab) _
  · show ((mv F (x r)).F (x a)).im = 0
    rw [mv_apply, Complex.sub_im]
    have h2 : (F.F (x a)).im = 0 := hr a ha
    have h3 : (F.F (x r)).im = 0 := h0
    rw [h2, h3, sub_zero]

/-- The sides of a line in a chart, near a time. -/
theorem line_sides (hf : ProperLine f) {F : Flattening} (hF : F.straight (pass (prj z f)) s) :
    ∀ᶠ w in 𝓝 (f s), (0 < (F.F (Complex.exp w + z)).im ↔ w ∈ upSet f) ∧
      ((F.F (Complex.exp w + z)).im < 0 ↔ w ∈ downSet f) := by
  obtain ⟨W, hW, h⟩ := N29_1.oriented_projected_sides
    (a := (⟨univ, f, fun _ _ => 0, 0⟩ : Passage)) (z := z) hf hF
  exact mem_of_superset hW h

/-- Two charts of one line have the same lower side nearby. -/
theorem chart_sides (hf : ProperLine f) {F G : Flattening} (hF : F.straight (pass (prj z f)) s)
    (hG : G.straight (pass (prj z f)) s) :
    ∀ᶠ q in 𝓝 (prj z f s), (0 < (F.F q).im ↔ 0 < (G.F q).im) ∧ ((F.F q).im < 0 ↔ (G.F q).im < 0) := by
  have ho : IsOpenMap fun w : ℂ => Complex.exp w + z :=
    (Homeomorph.addRight z).isOpenMap.comp Complex.isOpenMap_exp
  have h1 := (line_sides hf hF).and (line_sides hf hG)
  refine mem_of_superset (ho.image_mem_nhds h1) ?_
  rintro _ ⟨w, ⟨h2, h3⟩, rfl⟩
  exact ⟨h2.1.trans h3.1.symm, h2.2.trans h3.2.symm⟩

/-- A common tail gives common germs at the later times. -/
theorem germ_of_mat (h : Mat x y s t) : ∃ τ : ℝ → ℝ, Tendsto τ (𝓝[>] s) (𝓝 t) ∧ ∀ r > s, Germ x y r (τ r) := by
  classical
  obtain ⟨e, he⟩ := h
  let τ : ℝ → ℝ := fun r => if hr : s ≤ r then ((e ⟨r, hr⟩ : Ici t) : ℝ) else 0
  have hτ : ∀ r (hr : s ≤ r), τ r = ((e ⟨r, hr⟩ : Ici t) : ℝ) := fun r hr => dite_eq_left hr
  have hc : ContinuousOn τ (Ici s) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Ici s).domRestrict τ = fun q => ((e q : Ici t) : ℝ) := funext fun q => hτ q q.2
    rw [this]; exact continuous_subtype_val.comp e.continuous
  have h0 : τ s = t := by rw [hτ s le_rfl]; exact iso_base e
  refine ⟨τ, ?_, fun r hr => ⟨r - s, by linarith, τ, rfl, ?_, fun a ha b hb hab => ?_, fun q hq => ?_⟩⟩
  · have := (hc s self_mem_Ici).mono_left (nhdsWithin_mono s Ioi_subset_Ici_self)
    rwa [h0] at this
  · exact hc.mono fun q hq => by simpa using hq.1
  · have ha' : s ≤ a := by simpa using ha.1
    have hb' : s ≤ b := by simpa using hb.1
    rw [hτ a ha', hτ b hb']
    exact e.strictMono (show (⟨a, _⟩ : Ici s) < ⟨b, _⟩ from hab)
  · have hq' : s ≤ q := by simpa using hq.1
    rw [hτ q hq']; exact he ⟨q, hq'⟩

/-- Near the origin the real axis of the chart is the arc, at near times. -/
theorem axis_arc (hx : Continuous x) {G : Flattening} (hG : G.straight (pass x) s) {N : Set ℝ} (hN : N ∈ 𝓝 s) :
    ∃ η > 0, ∀ q, ‖G.F q‖ < η → (G.F q).im = 0 → ∃ r ∈ N, x r = q ∧ ((G.F q).re < 0 → r < s) ∧
      (0 < (G.F q).re → s < r) := by
  obtain ⟨-, h0, M, hM, hm, hr⟩ := hG
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hN hM)
  have hI : Icc (s - δ / 2) (s + δ / 2) ⊆ N ∩ M := fun r hr => hsub (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have h0' : (G.F (x s)).re = 0 := by
    have : G.F (x s) = 0 := h0
    rw [this]; rfl
  have ms : s ∈ Icc (s - δ / 2) (s + δ / 2) := ⟨by linarith, by linarith⟩
  have ml : s - δ / 2 ∈ Icc (s - δ / 2) (s + δ / 2) := ⟨le_rfl, by linarith⟩
  have mr : s + δ / 2 ∈ Icc (s - δ / 2) (s + δ / 2) := ⟨by linarith, le_rfl⟩
  have hl : (G.F (x (s - δ / 2))).re < 0 := by
    have := hm (hI ml).2 (hI ms).2 (by linarith); exact h0' ▸ this
  have hu : 0 < (G.F (x (s + δ / 2))).re := by
    have := hm (hI ms).2 (hI mr).2 (by linarith); exact h0' ▸ this
  refine ⟨min (-(G.F (x (s - δ / 2))).re) (G.F (x (s + δ / 2))).re, lt_min (by linarith) hu, fun q hq hq' => ?_⟩
  have h1 := (Complex.abs_re_le_norm (G.F q)).trans_lt hq
  rw [abs_lt] at h1
  have h2 : (G.F q).re ∈ Icc (G.F (x (s - δ / 2))).re (G.F (x (s + δ / 2))).re :=
    ⟨by linarith [min_le_left (-(G.F (x (s - δ / 2))).re) (G.F (x (s + δ / 2))).re],
      by linarith [min_le_right (-(G.F (x (s - δ / 2))).re) (G.F (x (s + δ / 2))).re]⟩
  have hc : Continuous fun r => (G.F (x r)).re := Complex.continuous_re.comp (G.F.continuous.comp hx)
  obtain ⟨r, hrI, h3⟩ := intermediate_value_Icc (by linarith) hc.continuousOn h2
  have h4 : x r = q := G.F.injective (Complex.ext h3 ((hr r (hI hrI).2).trans hq'.symm))
  refine ⟨r, (hI hrI).1, h4, fun hn => ?_, fun hp => ?_⟩
  · have h5 : (G.F (x r)).re < (G.F (x s)).re := by rw [h0', h4]; exact hn
    exact (hm.lt_iff_lt (hI hrI).2 (hI ms).2).1 h5
  · have h5 : (G.F (x s)).re < (G.F (x r)).re := by rw [h0', h4]; exact hp
    exact (hm.lt_iff_lt (hI ms).2 (hI hrI).2).1 h5

end IGBlueprint.Lib.N32_1Fin
