import IGBlueprint.Lib.N12_2FinBalBot
import IGBlueprint.Lib.N12_2FinBalTop

/-!
# Node 12.2: symmetric reference law, the walks when the ends of a wall are changed

`BufL`: the laws of the two arcs in the pocket of a middle path converge. `buf_bottom`, `buf_top`: this holds when the bottom or
the top displacement is changed at a point which escapes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin.BalP

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin IGBlueprint.Lib.N9_4Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {u : Wall}

/-- Convergence of the walks on one side of a fixed middle path. -/
def BufL (k : ℝ) (s : Side) (u : Wall) (v : ℕ → Wall) (M : Curve) : Prop := ∀ g : WalkPair → ℝ, LipT g →
  Tendsto (fun n => ∫ c, g c ∂bufferedWalks k s (v n) M) atTop (𝓝 (∫ c, g c ∂bufferedWalks k s u M))

/-- The direct laws converge if the means of tests are lower semicontinuous. -/
theorem dwl_lim {v : ℕ → Wall} (hD : Dbl k s u) (hDv : ∀ n, Dbl k s (v n))
    (h : ∀ g : Curve × Curve → ℝ≥0∞, Continuous g → ∀ M : ℝ≥0∞, M ≠ ⊤ → (∀ c, g c ≤ M) → ∀ c < E2 k s g u,
      ∀ᶠ n in atTop, c < E2 k s g (v n)) {f : WalkPair → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ c, |f c| ≤ C) :
    Tendsto (fun n => ∫ c, f c ∂directWalkLaw k s (v n)) atTop (𝓝 (∫ c, f c ∂directWalkLaw k s u)) := by
  have := dwl_prob hD
  have := fun n => dwl_prob (hDv n)
  have e : ∀ {u : Wall}, Dbl k s u → ∀ g : WalkPair → ℝ≥0∞, Continuous g →
      ∫⁻ c, g c ∂directWalkLaw k s u = E2 k s g u := fun hD g hg =>
    lintegral_map' hg.measurable.aemeasurable hD.meas
  refine weak_of_low (fun g hg M hM hgM a ha => ?_) hf hC
  rw [e hD g hg] at ha
  filter_upwards [h g hg M hM hgM a ha] with n hn
  rwa [e (hDv n) g hg]

/-- From the direct walks to the walks in the pocket. -/
theorem buf_of (H : Fam k) {M : Curve} (hM : Middle M) {v : ℕ → Wall} (hu : u.valid) (hv : ∀ n, (v n).valid)
    (h : ∀ T : ℝ ≃o ℝ, T 0 = 0 → ∀ f : WalkPair → ℝ, Continuous f → (∃ C, ∀ c, |f c| ≤ C) →
      Tendsto (fun n => ∫ c, f c ∂directWalkLaw k s (mvU T (v n))) atTop (𝓝 (∫ c, f c ∂directWalkLaw k s (mvU T u)))) :
    BufL k s u v M := by
  intro g hg
  obtain ⟨⟨K, hK⟩, C, hC⟩ := hg
  obtain ⟨T, h0, hT⟩ := inSide_eq_mv hM s
  have hc : Continuous (wmap (incident M s.sign).chart) := wmap_cont (middle_opp hM s).emb.cont
  have mg : Measurable g := hK.continuous.measurable
  have key : ∀ w : Wall, w.valid → ∫ c, g c ∂bufferedWalks k s w M =
      ∫ c, g (wmap (incident M s.sign).chart c) ∂directWalkLaw k s (mvU T w) := by
    intro w hw
    have h1 := buf_eq (H.base s _ (inSide_valid hM hw))
    rw [hT w hw] at h1
    rw [h1]
    exact integral_map hc.measurable.aemeasurable mg.aestronglyMeasurable
  have h2 := h T h0 (fun c => g (wmap (incident M s.sign).chart c)) (hK.continuous.comp hc) ⟨C, fun c => hC _⟩
  rw [key u hu]
  exact h2.congr fun n => (key _ (hv n)).symm

/-- **The bottom displacement is changed close to the root.** -/
theorem buf_bottom (H : Fam k) (hk : ordinary k) {M : Curve} (hM : Middle M) (hu : u.valid) (hβ : u.bottom < 0) {a : ℕ → ℝ}
    (ha : ∀ j, 0 < a j ∧ ∀ m ∈ u.steps, a j < m.1) (ha0 : Tendsto a atTop (𝓝 0)) :
    BufL k s u (fun j => u.changeBottom (a j)) M := by
  refine buf_of H hM hu (fun j => N8_4Fin.cb_valid hu (ha j).1 (ha j).2) fun T h0 f hf ⟨C, hC⟩ => ?_
  have hu' := mvU_valid h0 hu
  have ha' : ∀ j, 0 < T (a j) ∧ ∀ m ∈ (mvU T u).steps, T (a j) < m.1 := fun j => by
    refine ⟨by rw [← h0]; exact T.lt_iff_lt.2 (ha j).1, fun m hm => ?_⟩
    obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
    exact T.lt_iff_lt.2 ((ha j).2 m' hm')
  have ht : Tendsto (fun j => T (a j)) atTop (𝓝 0) := by
    have := (T.continuous.tendsto 0).comp ha0
    rwa [h0] at this
  have hD : Dbl k s (mvU T u) := dbl_of (H.base s _ hu')
  have hDv : ∀ j, Dbl k s ((mvU T u).changeBottom (T (a j))) := fun j =>
    dbl_of (H.base s _ (N8_4Fin.cb_valid hu' (ha' j).1 (ha' j).2))
  have hβ' : (mvU T u).bottom < 0 := hβ
  have key := dwl_lim (v := fun j => (mvU T u).changeBottom (T (a j))) hD hDv (fun g hg M _ _ c hc =>
    bottom_lower2 (u := mvU T u) (a := fun j => T (a j)) hk (fun s => aeFit hk s) hg hβ' ha' ht hD hDv hc) hf hC
  exact key

/-- **The top displacement is changed far away.** -/
theorem buf_top (H : Fam k) (hk : ordinary k) {M : Curve} (hM : Middle M) (hu : u.valid) (ht : u.top < 0) {b : ℕ → ℝ}
    (hc : ∀ n, 0 < b n ∧ ∀ m ∈ u.steps, m.1 < b n) (hb : Tendsto b atTop atTop) :
    BufL k s u (fun j => u.changeTop (b j)) M := by
  have hbv : ∀ j, (u.changeTop (b j)).valid := fun j => N8_2Fin.ct_valid hu (hc j).1 (hc j).2
  refine buf_of H hM hu hbv fun T h0 f hf ⟨C, hC⟩ => ?_
  have hu' := mvU_valid h0 hu
  have et : (mvU T u).top = u.top := by
    rw [N8_1Fin.top_eq, N8_1Fin.top_eq]
    simp only [mvU, mvM, List.map_map, Function.comp_def]
  have he : ∀ n, mvU T (u.changeTop (b n)) = (mvU T u).changeTop (T (b n)) := fun n => by
    unfold Wall.changeTop
    rw [et]
    simp only [mvU, mvM, List.map_append, List.map_cons, List.map_nil]
  have hbv' : ∀ n, ((mvU T u).changeTop (T (b n))).valid := fun n => by
    rw [← he]; exact mvU_valid h0 (hbv n)
  have HD : ∀ (s : Side) (u : Wall), u.valid → Dbl k s u := fun s u hu => dbl_of (H.base s u hu)
  simp only [he]
  exact dwl_lim (HD s _ hu') (fun n => HD s _ (hbv' n)) (fun g hg _ hM hgM c hc => top_lower2 hk HD s hu'
    (by rwa [et]) hg hM hgM hbv' (T.tendsto_atTop.comp hb) hc) hf hC

end IGBlueprint.Lib.N12_2Fin.BalP
