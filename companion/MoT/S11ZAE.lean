import MoT.S11ZAC
import MoT.S11ZAD

/-!
# 11.Za, part E: finitely many roots

`roots_of_model`: if the zoom at each root under the model law `G - θ_i log|z|` is known (the three clauses of 11.Za2), then the zooms at
finitely many roots tend jointly to independent wedges for every joint law which is absolutely continuous near the roots.
Text `13-roots.tex` 88 to 102.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist tvDist_triangle)
open scoped NNReal ENNReal Real Classical

namespace MoT.S11ZA

open Anc

variable {γ : ℝ} {ι : Type}

/-- All fields on radius `r` about their roots. -/
def nears (r : ℝ) (p : ι → HField) (i : ι) : Fld (ballWin hWin r) := near r (p i)

theorem measurable_nears (r : ℝ) : Measurable (nears r : (ι → HField) → _) :=
  measurable_pi_iff.2 fun i => (S11ZG.measurable_near r).comp (measurable_pi_apply i)

/-- All zooms on the window of radius `R`. -/
def zooms (γ : ℝ) (s : ι → Side) (r R b : ℝ) (p : ι → HField) (i : ι) : Fld (ballWin hWin R) := near R (zoom γ (.len (s i)) r b (p i))

theorem measurable_fix (r b : ℝ) : Measurable fun h : HField => (r, b, h) := measurable_const.prodMk (measurable_const.prodMk measurable_id)

theorem measurable_one (s : Side) (r R b : ℝ) : Measurable fun h : HField => near R (zoom γ (.len s) r b h) := by
  have h1 : Measurable fun h : HField => zoom γ (.len s) r b h :=
    Measurable.comp (g := fun q : ℝ × ℝ × HField => zoom γ (.len s) q.1 q.2.1 q.2.2) (f := fun h : HField => (r, b, h))
      (measurable_zoom s) (measurable_fix r b)
  exact (S11ZG.measurable_near R).comp h1

theorem measurable_oneScale (s : Side) (r b : ℝ) : Measurable fun h : HField => zoomScale γ (.len s) r b h :=
  Measurable.comp (g := fun q : ℝ × ℝ × HField => zoomScale γ (.len s) q.1 q.2.1 q.2.2) (f := fun h : HField => (r, b, h))
    (measurable_zoomScale s) (measurable_fix r b)

theorem measurable_zooms (s : ι → Side) (r R b : ℝ) : Measurable (zooms γ s r R b) :=
  measurable_pi_iff.2 fun i => (measurable_one (s i) r R b).comp (measurable_pi_apply i)

/-- The zooms can be read on radius `δ`. -/
def readable (γ : ℝ) (s : ι → Side) (r R δ b : ℝ) : Set (ι → HField) :=
  {p | ∀ i, zoomScale γ (.len (s i)) δ b (p i) = zoomScale γ (.len (s i)) r b (p i) ∧ zoomScale γ (.len (s i)) r b (p i) * R ≤ δ}

/-- The event `S` of the zooms, read on radius `δ`. -/
def onSmall (γ : ℝ) (s : ι → Side) (R δ b : ℝ) (S : Set (ι → Fld (ballWin hWin R))) : Set (ι → HField) :=
  {p | (∀ i, zoomScale γ (.len (s i)) δ b (p i) * R ≤ δ) ∧ zooms γ s δ R b p ∈ S}

theorem mem_onSmall {s : ι → Side} {r R δ b : ℝ} {S : Set (ι → Fld (ballWin hWin R))} {p : ι → HField} (hp : p ∈ readable γ s r R δ b) :
    p ∈ onSmall γ s R δ b S ↔ zooms γ s r R b p ∈ S := by
  have e : zooms γ s δ R b p = zooms γ s r R b p := funext fun i => by unfold zooms zoom; rw [(hp i).1]
  have h1 : ∀ i, zoomScale γ (.len (s i)) δ b (p i) * R ≤ δ := fun i => by rw [(hp i).1]; exact (hp i).2
  exact ⟨fun h => e ▸ h.2, fun h => ⟨h1, e.symm ▸ h⟩⟩

theorem meas_scale (s : ι → Side) (r b : ℝ) (i : ι) : Measurable fun p : ι → HField => zoomScale γ (.len (s i)) r b (p i) :=
  (measurable_oneScale (s i) r b).comp (measurable_pi_apply i)

theorem readable_event [Fintype ι] (s : ι → Side) {r R δ b : ℝ} (hδ : δ ≤ r) :
    MeasurableSet[MeasurableSpace.comap (nears r) inferInstance] (readable γ s r R δ b)ᶜ := by
  have := LQGMetric.standardBorelSpace_distOn hWin
  have := LQGMetric.standardBorelSpace_distOn (ballWin hWin r)
  refine MeasurableSet.compl (saturated (measurable_nears r) ?_ fun p p' he hp i => ?_)
  · have e : readable γ s r R δ b = ⋂ i, {p | zoomScale γ (.len (s i)) δ b (p i) = zoomScale γ (.len (s i)) r b (p i)} ∩
        {p | zoomScale γ (.len (s i)) r b (p i) * R ≤ δ} := by
      ext p; simp only [mem_iInter]; rfl
    rw [e]
    exact MeasurableSet.iInter fun i => (measurableSet_eq_fun (meas_scale s δ b i) (meas_scale s r b i)).inter
      (measurableSet_le ((meas_scale s r b i).mul_const R) measurable_const)
  · have h1 : near r (p' i) = near r (p i) := (congrFun he i).symm
    rw [zoomScale_near (s i) r b h1, zoomScale_near (s i) δ b (near_mono hδ h1)]
    exact hp i

theorem onSmall_event [Fintype ι] (s : ι → Side) {R δ b : ℝ} {S : Set (ι → Fld (ballWin hWin R))} (hS : MeasurableSet S) :
    MeasurableSet[MeasurableSpace.comap (nears δ) inferInstance] (onSmall γ s R δ b S) := by
  have := LQGMetric.standardBorelSpace_distOn hWin
  have := LQGMetric.standardBorelSpace_distOn (ballWin hWin δ)
  refine saturated (measurable_nears δ) ?_ fun p p' he hp => ?_
  · have e : onSmall γ s R δ b S = (⋂ i, {p | zoomScale γ (.len (s i)) δ b (p i) * R ≤ δ}) ∩ zooms γ s δ R b ⁻¹' S := by
      ext p; simp only [mem_inter_iff, mem_iInter]; rfl
    rw [e]
    exact (MeasurableSet.iInter fun i => measurableSet_le ((meas_scale s δ b i).mul_const R) measurable_const).inter
      (measurable_zooms s δ R b hS)
  · have h1 : ∀ i, near δ (p' i) = near δ (p i) := fun i => (congrFun he i).symm
    have h2 : ∀ i, zoomScale γ (.len (s i)) δ b (p' i) = zoomScale γ (.len (s i)) δ b (p i) := fun i => zoomScale_near (s i) δ b (h1 i)
    refine ⟨fun i => by rw [h2]; exact hp.1 i, ?_⟩
    have e : zooms γ s δ R b p' = zooms γ s δ R b p := funext fun i => by
      unfold zooms zoom
      rw [h2]
      exact rescale_near (zoomScale_pos _ _ _ _) (hp.1 i) b (h1 i)
    rw [e]; exact hp.2

/-! ## The germ -/

variable [Fintype ι]

/-- The radii `1/(n+1)`. -/
abbrev rd (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem nears_le_fam (n : ℕ) : MeasurableSpace.comap (nears (rd n)) inferInstance ≤ S11ZG.famN ι hWin n := by
  refine Measurable.comap_le ?_
  refine @measurable_pi_iff _ _ _ (S11ZG.famN ι hWin n) _ _ |>.2 fun i => ?_
  rw [measurable_iff_comap_le]
  refine le_trans (le_of_eq ?_) (le_iSup₂_of_le i (Finset.mem_univ i) le_rfl)
  rw [MeasurableSpace.comap_comp]; rfl

theorem fam_le_nears {n : ℕ} {r : ℝ} (h : rd n ≤ r) : S11ZG.famN ι hWin n ≤ MeasurableSpace.comap (nears r) inferInstance := by
  refine iSup₂_le fun i _ => (MeasurableSpace.comap_mono (S11ZG.comap_near_mono hWin h)).trans ?_
  have e : (near r : HField → _) ∘ (fun p : ι → HField => p i) = (fun q : ι → Fld (ballWin hWin r) => q i) ∘ nears r := rfl
  rw [MeasurableSpace.comap_comp, e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le

theorem rd_small {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop, rd n ≤ r :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr)).mono fun _ h => h.le

/-! ## The comparison -/

variable {θ : ι → ℝ} {s : ι → Side} {r : ℝ}

/-- Under the model the zooms can be read on radius `δ`, with probability tending to one. -/
theorem model_readable
    (h1 : ∀ i, ∀ ρ > 0, Tendsto (fun b => modelH (θ i) {h | ρ ≤ zoomScale γ (.len (s i)) r b h}) atTop (𝓝 0))
    (h2 : ∀ i, ∀ ρ ∈ Ioc 0 r, ∀ᵐ h ∂modelH (θ i), ∀ b : ℝ, zoomScale γ (.len (s i)) r b h < ρ →
      0 < zoomScale γ (.len (s i)) r b h ∧
        (zoomScale γ (.len (s i)) r b h < 1 → zoomScale γ (.len (s i)) ρ b h = zoomScale γ (.len (s i)) r b h))
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδr : δ ≤ r) :
    Tendsto (fun b => (Measure.pi fun i => modelH (θ i)) (readable γ s r R δ b)ᶜ) atTop (𝓝 0) := by
  set κ := min (min δ 1) (δ / R)
  have hκ : 0 < κ := lt_min (lt_min hδ one_pos) (div_pos hδ hR)
  have hs : Tendsto (fun b => ∑ i, modelH (θ i) {h | κ ≤ zoomScale γ (.len (s i)) r b h}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => h1 i κ hκ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le) fun b => ?_
  have hae : ∀ᵐ p ∂Measure.pi fun i => modelH (θ i), ∀ i, ∀ b : ℝ, zoomScale γ (.len (s i)) r b (p i) < δ →
      0 < zoomScale γ (.len (s i)) r b (p i) ∧
        (zoomScale γ (.len (s i)) r b (p i) < 1 → zoomScale γ (.len (s i)) δ b (p i) = zoomScale γ (.len (s i)) r b (p i)) :=
    ae_all_iff.2 fun i => (measurePreserving_eval (fun i => modelH (θ i)) i).quasiMeasurePreserving.ae (h2 i δ ⟨hδ, hδr⟩)
  calc (Measure.pi fun i => modelH (θ i)) (readable γ s r R δ b)ᶜ
      ≤ (Measure.pi fun i => modelH (θ i)) (⋃ i, (fun p : ι → HField => p i) ⁻¹' {h | κ ≤ zoomScale γ (.len (s i)) r b h}) := by
        refine measure_mono_ae (hae.mono fun p hp hn => ?_)
        by_contra hc
        refine hn fun i => ?_
        have hi : zoomScale γ (.len (s i)) r b (p i) < κ := not_le.1 fun h => hc (mem_iUnion.2 ⟨i, h⟩)
        have a1 : zoomScale γ (.len (s i)) r b (p i) < δ := hi.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        have a2 : zoomScale γ (.len (s i)) r b (p i) < 1 := hi.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        exact ⟨(hp i b a1).2 a2, ((le_div_iff₀ hR).1 (hi.le.trans (min_le_right _ _)))⟩
    _ ≤ ∑ i, (Measure.pi fun i => modelH (θ i)) ((fun p : ι → HField => p i) ⁻¹' {h | κ ≤ zoomScale γ (.len (s i)) r b h}) :=
        measure_iUnion_fintype_le _ _
    _ = _ := Finset.sum_congr rfl fun i _ =>
        (measurePreserving_eval (fun i => modelH (θ i)) i).measure_preimage
          (measurableSet_le measurable_const (measurable_oneScale (s i) r b)).nullMeasurableSet

/-- A law with a density near the roots has the same zooms as the model, in the limit. -/
theorem compare (hr : 0 < r) {N : Measure (ι → HField)} [IsProbabilityMeasure N]
    (hac : N.map (nears r) ≪ (Measure.pi fun i => modelH (θ i)).map (nears r)) {R : ℝ}
    (hread : ∀ δ, 0 < δ → δ ≤ r → Tendsto (fun b => (Measure.pi fun i => modelH (θ i)) (readable γ s r R δ b)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun b => tvDist (N.map (zooms γ s r R b)) ((Measure.pi fun i => modelH (θ i)).map (zooms γ s r R b))) atTop (𝓝 0) := by
  set M := Measure.pi fun i => modelH (θ i)
  refine ENNReal.tendsto_nhds_zero.2 fun c hc => ?_
  have hc1 : min c 1 ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  set ε := (min c 1).toReal / 3 with hε'
  have hε : 0 < ε := div_pos (ENNReal.toReal_pos (lt_min hc one_pos).ne' hc1) (by norm_num)
  have hsum : ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε ≤ c := by
    rw [← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_add (by positivity) hε.le, show ε + ε + ε = (min c 1).toReal by rw [hε']; ring,
      ENNReal.ofReal_toReal hc1]
    exact min_le_left _ _
  have hclose := germ_close (measurable_nears r) hac (S11ZG.famN_le hWin) (S11ZG.famN_anti hWin)
    (S11ZG.fam_trivial (fun i => modelH (θ i)) fun i => S11ZG.germ_half (θ i)) ((rd_small hr).mono fun n hn => fam_le_nears hn) hε
  obtain ⟨n, hn, hnr⟩ := (hclose.and (rd_small hr)).exists
  have hn0 : 0 < rd n := by unfold rd; positivity
  have hM := hread (rd n) hn0 hnr
  have hN := small_events (measurable_nears r) hac (fun b => readable_event s hnr) hM
  have hε2 : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hM _ hε2, ENNReal.tendsto_nhds_zero.1 hN _ hε2] with b hMb hNb
  have hm := measurable_zooms (γ := γ) s r R b
  have a1 : ∀ (L : Measure (ι → HField)) (S : Set (ι → Fld (ballWin hWin R))),
      L (zooms γ s r R b ⁻¹' S) ≤ L (onSmall γ s R (rd n) b S) + L (readable γ s r R (rd n) b)ᶜ := fun L S =>
    (measure_mono fun p hp => by
      by_cases h : p ∈ readable γ s r R (rd n) b
      · exact Or.inl ((mem_onSmall h).2 hp)
      · exact Or.inr h).trans (measure_union_le _ _)
  have a2 : ∀ (L : Measure (ι → HField)) (S : Set (ι → Fld (ballWin hWin R))),
      L (onSmall γ s R (rd n) b S) ≤ L (zooms γ s r R b ⁻¹' S) + L (readable γ s r R (rd n) b)ᶜ := fun L S =>
    (measure_mono fun p hp => by
      by_cases h : p ∈ readable γ s r R (rd n) b
      · exact Or.inl ((mem_onSmall h).1 hp)
      · exact Or.inr h).trans (measure_union_le _ _)
  have a3 : ∀ {x y z u v e : ℝ≥0∞}, x ≤ y + e → y ≤ z + e → z ≤ u + e → e + e + e ≤ v → x ≤ u + v := fun {x y z u v e} p q w t =>
    calc x ≤ u + e + e + e := p.trans (add_le_add_left (q.trans (add_le_add_left w e)) e)
      _ = u + (e + e + e) := by ring
      _ ≤ u + v := add_le_add_right t u
  refine QuantumZipper.D3Plus.tvDist_le_of_forall_le (fun S hS => ?_) fun S hS => ?_ <;>
    rw [Measure.map_apply hm hS, Measure.map_apply hm hS]
  · have h3 := hn _ (nears_le_fam n _ (onSmall_event (γ := γ) s (b := b) hS))
    exact a3 ((a1 N S).trans (add_le_add_right hNb _)) h3.1 ((a2 M S).trans (add_le_add_right hMb _)) hsum
  · have h3 := hn _ (nears_le_fam n _ (onSmall_event (γ := γ) s (b := b) hS))
    exact a3 ((a1 M S).trans (add_le_add_right hMb _)) h3.2 ((a2 N S).trans (add_le_add_right hNb _)) hsum

/-- **11.Za3 from 11.Za2.** -/
theorem roots_of_model {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : ι → Ω → HField}
    (hm : ∀ i, AEMeasurable (h i) P) (hr : 0 < r)
    (h1 : ∀ i, ∀ ρ > 0, Tendsto (fun b => modelH (θ i) {h | ρ ≤ zoomScale γ (.len (s i)) r b h}) atTop (𝓝 0))
    (h2 : ∀ i, ∀ ρ ∈ Ioc 0 r, ∀ᵐ h ∂modelH (θ i), ∀ b : ℝ, zoomScale γ (.len (s i)) r b h < ρ →
      0 < zoomScale γ (.len (s i)) r b h ∧
        (zoomScale γ (.len (s i)) r b h < 1 → zoomScale γ (.len (s i)) ρ b h = zoomScale γ (.len (s i)) r b h))
    (h3 : ∀ i, ∀ R > 0, Tendsto (fun b => tvDist ((modelH (θ i)).map fun h => near R (zoom γ (.len (s i)) r b h))
      ((unitWedge γ (γ ^ 2 + 2 - γ * θ i) (.len (s i))).map (near R))) atTop (𝓝 0))
    (hac : P.map (fun ω i => near r (h i ω)) ≪ Measure.pi fun i => (modelH (θ i)).map (near r)) :
    ∀ R > 0,
      Tendsto (fun b => tvDist (P.map fun ω i => near R (zoom γ (.len (s i)) r b (h i ω)))
        (Measure.pi fun i => (unitWedge γ (γ ^ 2 + 2 - γ * θ i) (.len (s i))).map (near R))) atTop (𝓝 0) := by
  intro R hR
  have hU : ∀ i, IsProbabilityMeasure (unitWedge γ (γ ^ 2 + 2 - γ * θ i) (.len (s i))) := fun i => by unfold unitWedge; infer_instance
  set M := Measure.pi fun i => modelH (θ i) with hM
  have hH : AEMeasurable (fun ω i => h i ω) P := AEMeasurable.of_eval hm
  set N := P.map fun ω i => h i ω with hN
  have e1 : N.map (nears r) = P.map fun ω i => near r (h i ω) :=
    AEMeasurable.map_map_of_aemeasurable (measurable_nears r).aemeasurable hH
  have e2 : M.map (nears r) = Measure.pi fun i => (modelH (θ i)).map (near r) :=
    Measure.pi_map_pi fun i => (S11ZG.measurable_near r).aemeasurable
  have e3 : ∀ b, N.map (zooms γ s r R b) = P.map fun ω i => near R (zoom γ (.len (s i)) r b (h i ω)) := fun b =>
    AEMeasurable.map_map_of_aemeasurable (measurable_zooms s r R b).aemeasurable hH
  have e4 : ∀ b, M.map (zooms γ s r R b) = Measure.pi fun i => (modelH (θ i)).map fun h => near R (zoom γ (.len (s i)) r b h) := fun b =>
    Measure.pi_map_pi fun i => (measurable_one (s i) r R b).aemeasurable
  have k1 := compare (γ := γ) (s := s) (R := R) (N := N) hr (by rw [e1, e2]; exact hac)
    fun δ hδ hδr => model_readable h1 h2 hR hδ hδr
  have k2 : Tendsto (fun b => ∑ i, tvDist ((modelH (θ i)).map fun h => near R (zoom γ (.len (s i)) r b h))
      ((unitWedge γ (γ ^ 2 + 2 - γ * θ i) (.len (s i))).map (near R))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => h3 i R hR
  have k3 := k1.add k2
  rw [add_zero] at k3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k3 (fun _ => zero_le) fun b => ?_
  show tvDist _ _ ≤ _
  rw [← e3 b]
  refine (tvDist_triangle (ν := M.map (zooms γ s r R b))).trans (add_le_add le_rfl ?_)
  rw [e4 b]
  exact tv_pi _ _

end MoT.S11ZA
