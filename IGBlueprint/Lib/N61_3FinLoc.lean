import IGBlueprint.Lib.N51_1FinTreCod
import IGBlueprint.Lib.N51_3FinTre
import IGBlueprint.Lib.N51_1FinTreBdy
import IGBlueprint.Lib.N37_3CapPath
import IGBlueprint.Lib.N4_1Final
import IGBlueprint.Lib.N14_1Pair

/-!
# Node 61.3, `LocStep`, first part: two chords with one beginning have targets with one beginning

`same_segment`: the chords of two words which match in a cap agree in it if their fields agree there (4.1; the proof of
`N14_1.identity_launch_same_segment`, with the proved form of 4.1). `arcs_same`: if the path to the interior target stays in the cap and the pole
stays with the target, the two radial paths have the same driver.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_1Fin.Tre (Av split_prefix prefix_map toH_inj dom_of_tips)
open IGBlueprint.Lib.N49_3Fin (Run toH cut_trace cut_strict)
open IGBlueprint.Lib.StrongMarkov (prefix_trans prefix_part prefix_self_part)

local notation "I" => unitInterval

/-- **The chords agree in the cap.** -/
theorem same_segment {N : Nest} (hN : N.valid) {k : ℝ} (hk : 0 < k) {w v : Word} (hw : w.ready) (hv : v.ready)
    (hmatch : (N37_3.idLaunch w).matchesOn N k (N37_3.idLaunch v)) (J : Measure (HField × HField))
    (hJ1 : J.map Prod.fst ≪ w.field k) (hJ2 : J.map Prod.snd ≪ v.field k)
    (hfield : ∀ᵐ z ∂J, restrictField N.middle.inside z.1 = restrictField N.middle.inside z.2) :
    ∀ᵐ z ∂J, (graphPath k w z.1).through N.inner.edge.trace = (graphPath k v z.2).through N.inner.edge.trace := by
  obtain ⟨_, G, hG, hA, hB⟩ := (N4_1Final.n4_1 k hk).1 N _ _ hN (N37_3.idLaunch_valid hN hw) (N37_3.idLaunch_valid hN hv) hmatch
  have hlaunch {u : Word} (hu : u.ready) (h : (N37_3.idLaunch u).agreement N k G) :
      ∀ᵐ H ∂u.field k, G (restrictField N.middle.inside H) = (graphPath k u H).through N.inner.edge.trace := by
    have hpath := N14_1.pathOf_graphPath hk hu.1 ⟨aemeasurable_id, Measure.map_id⟩
    have hreg : ∀ᵐ z ∂paired k u, z.1.start = pt 0 ∧ z.1.trace ⊆ closure half := by
      refine ae_of_ae_map (μ := paired k u) measurable_fst.aemeasurable
        (p := fun c : Curve => c.start = pt 0 ∧ c.trace ⊆ closure half) ?_
      rw [N15_6.paired_fst hk hu.1]
      have hstart := N4_3Start.ae_start hk hu.1 (PathMeasurable.aemeasurable_path hk hu.1)
      simpa only [realPt, Complex.ofReal_zero] using hstart.and (N3_2.ae_trace hk hu.1)
    have h' : ∀ᵐ z ∂paired k u, G (restrictField N.middle.inside z.2) = z.1.through N.inner.edge.trace := by
      filter_upwards [h.1, hreg] with z hz hreg'
      rw [N37_3.localField_id hN k u z.2, N37_3.segment_id hN u hreg'.1 hreg'.2] at hz
      exact hz
    rw [← hpath.2] at h'
    exact ae_of_ae_map hpath.1 h'
  have hAw := ae_of_ae_map measurable_fst.aemeasurable (hJ1.ae_le (hlaunch hw hA))
  have hBv := ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le (hlaunch hv hB))
  filter_upwards [hAw, hBv, hfield] with z ha hb hf
  rw [← ha, ← hb, hf]

/-- A beginning which misses `E` ends before the first visit to `E`. -/
theorem prefix_through {B c : Curve} {E : Set Sph} (hB : B.Prefix c) (hd : Disjoint B.trace E) : B.Prefix (c.through E) := by
  obtain ⟨τ, hτ, rfl⟩ := hB
  refine prefix_part hτ (N15_3G1Cut.firstTime_mem c E) (not_lt.1 fun h => ?_)
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) h
  rcases ht with rfl | ⟨ht, htE⟩
  · exact absurd hτ.2 (not_le.2 hlt)
  · refine disjoint_left.1 hd ?_ htE
    rw [N49_3Fin.trace_part c hτ]
    exact ⟨t, ⟨ht.1, hlt.le⟩, rfl⟩

variable {u : ℂ} {a₁ a₂ : CircleWord} {r₁ r₂ : Radial}

/-- The cut of a radial path is a beginning of its image. -/
theorem cut_prefix {a : CircleWord} {r : Radial} (hu : u ∈ H) (h : Run a r) (t : ℝ≥0) :
    ((r.arc t).map (diskToHalf u)).Prefix (r.path.map (diskToHalf u)) := by
  obtain ⟨τ, hτ, e⟩ := h.whole.arc_path t
  exact prefix_map ⟨τ, hτ, e.symm⟩ (N59_2Fin.continuous_diskToHalf u hu)

/-- **A beginning which misses the target ends before a cut.** -/
theorem prefix_cut {a : CircleWord} {r : Radial} (hu : u ∈ H) (h : Run a r) {B : Curve} (hB : B.Prefix (r.path.map (diskToHalf u)))
    (h0 : pt u ∉ B.trace) : ∃ S, B.Prefix ((r.arc S).map (diskToHalf u)) := by
  by_contra hn
  push Not at hn
  have h1 : ∀ S, ((r.arc S).map (diskToHalf u)).trace ⊆ B.trace := fun S => by
    obtain ⟨x, hx, ex⟩ := hB
    obtain ⟨y, hy, ey⟩ := cut_prefix hu h S
    rcases le_total x y with hxy | hxy
    · exact absurd (by rw [← ex, ← ey]; exact prefix_part hx hy hxy) (hn S)
    · rw [← ex, ← ey]
      exact N49_3Fin.trace_prefix (prefix_part hy hx hxy)
  have h2 : ∀ S : ℝ≥0, toH u (r.tip S) ∈ B.trace := fun S => h1 S (by
    rw [cut_trace h.whole hu]; exact ⟨_, ⟨S, ⟨zero_le, le_rfl⟩, rfl⟩, rfl⟩)
  have h3 : Tendsto (fun S => toH u (r.tip S)) atTop (𝓝 (toH u 0)) :=
    ((((N59_2Fin.continuous_diskToHalf u hu).comp OnePoint.continuous_coe).tendsto 0).comp h.whole.lim)
  have h4 := (N51_1Fin.Tre.closed_trace B).mem_of_tendsto h3 (Eventually.of_forall h2)
  refine h0 ?_
  have : toH u 0 = pt u := by show diskToHalf u (pt 0) = _; rw [N33_1Fin.diskToHalf_pt (by norm_num)]; simp [N33_1Fin.dh]
  rwa [this] at h4

/-- **The two radial paths have the same driver.** -/
theorem arcs_same (hu : u ∈ H) (h₁ : Run a₁ r₁) (h₂ : Run a₂ r₂) (h0 : r₁.W 0 = r₂.W 0) {c₁ c₂ : Curve} {E : Set Sph}
    (s₁ : (r₁.path.map (diskToHalf u)).toSplit half pole (pt u) = c₁.toSplit half pole (pt u))
    (s₂ : (r₂.path.map (diskToHalf u)).toSplit half pole (pt u) = c₂.toSplit half pole (pt u))
    (hth : c₁.through E = c₂.through E) {T : ℝ≥0} (hav : ∀ t < T, Av pole (pt u) ((r₁.arc t).map (diskToHalf u)))
    (hd : ∀ t < T, Disjoint ((r₁.arc t).map (diskToHalf u)).trace E) : ∀ t ≤ T, r₁.W t = r₂.W t := by
  have key : ∀ t < T, radialDomain r₁.W t = radialDomain r₂.W t := fun t ht => by
    set B := (r₁.arc t).map (diskToHalf u) with hB
    have p1 : B.Prefix c₁ := split_prefix s₁.symm (cut_prefix hu h₁ t) (hav t ht)
    have p2 : B.Prefix c₂ := by
      have p := prefix_through p1 (hd t ht)
      rw [hth] at p
      exact prefix_trans p ⟨_, N15_3G1Cut.firstTime_mem c₂ E, rfl⟩
    have p3 : B.Prefix (r₂.path.map (diskToHalf u)) := split_prefix s₂ p2 (hav t ht)
    obtain ⟨S, hS⟩ := prefix_cut hu h₂ p3 (hav t ht).2.1
    have hi := (toH_inj hu).image_injective
    have hS' : B.Prefix ((r₂.arc (S + 1)).map (diskToHalf u)) :=
      prefix_trans hS (prefix_map (h₂.whole.arc_prefix (le_add_of_nonneg_right zero_le_one)) (N59_2Fin.continuous_diskToHalf u hu))
    have hex : ∃ s, B.trace = toH u '' (radialTip r₂.W '' Icc 0 s) := by
      by_cases he : B = (r₂.arc (S + 1)).map (diskToHalf u)
      · exact ⟨S + 1, by rw [he, cut_trace h₂.whole hu]⟩
      · obtain ⟨s, -, hs⟩ := cut_strict h₂.whole hu (by positivity) ⟨hS', he⟩
        exact ⟨s, hs⟩
    obtain ⟨s, hs⟩ := hex
    rw [hB, cut_trace h₁.whole hu] at hs
    obtain ⟨rfl, h4⟩ := dom_of_tips h₁.gen h₂.gen (hi hs)
    exact h4
  have h5 : ∀ t < T, r₁.W t = r₂.W t := fun t ht =>
    N49_1Fin.drv_eq h₁.gen.cont h₂.gen.cont h0 (T := t) (fun s hs => key s (hs.trans_lt ht)) le_rfl
  intro t ht
  rcases ht.lt_or_eq with h | rfl
  · exact h5 t h
  · rcases (zero_le : 0 ≤ t).eq_or_lt with h6 | h6
    · rw [← h6]; exact h0
    · have h7 : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h6⟩
      exact tendsto_nhds_unique_of_eventuallyEq (h₁.gen.cont.continuousWithinAt (s := Iio t))
        (h₂.gen.cont.continuousWithinAt (s := Iio t)) (eventually_nhdsWithin_of_forall fun s hs => h5 s hs)

end IGBlueprint.Lib.N61_3Fin
