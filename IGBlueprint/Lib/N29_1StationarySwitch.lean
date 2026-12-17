import IGBlueprint.Lib.N29_1SideTranslate
import IGBlueprint.Lib.N29_1SwitchEvent
import IGBlueprint.Lib.N29_1Shift

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N29_1

private theorem map_add_nhdsLT (t c : ℝ) :
    Filter.map (fun u => u + c) (𝓝[<] t) = 𝓝[<] (t + c) := by
  have h := (Homeomorph.addRight c).isEmbedding.map_nhdsWithin_eq (Iio t) t
  change Filter.map (fun u => u + c) (𝓝[<] t) =
    𝓝[(fun u => u + c) '' Iio t] (t + c) at h
  have hI : (fun u => u + c) '' Iio t = Iio (t + c) := by
    ext u
    simp only [mem_image, mem_Iio]
    exact ⟨fun ⟨v, hv, he⟩ => by linarith, fun hu => ⟨u - c, by linarith, by ring⟩⟩
  rwa [hI] at h

private theorem map_add_nhdsGT (t c : ℝ) :
    Filter.map (fun u => u + c) (𝓝[>] t) = 𝓝[>] (t + c) := by
  have h := (Homeomorph.addRight c).isEmbedding.map_nhdsWithin_eq (Ioi t) t
  change Filter.map (fun u => u + c) (𝓝[>] t) =
    𝓝[(fun u => u + c) '' Ioi t] (t + c) at h
  have hI : (fun u => u + c) '' Ioi t = Ioi (t + c) := by
    ext u
    simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨v, hv, he⟩ => by linarith, fun hu => ⟨u - c, by linarith, by ring⟩⟩
  rwa [hI] at h

/-- A common spatial translation preserves the directed switch, with the corresponding time
shift on the second path. -/
theorem switches_translate {f f' b b' : ℝ → ℂ} (hf : ProperLine f) (hf' : ProperLine f')
    {w : ℂ} {c : ℝ} (hfr : range f' = (fun z => z + w) '' range f)
    (hb : ∀ s, b' s = b (s + c) + w) (t : ℝ) :
    Switches b' (upSet f') (downSet f') t ↔ Switches b (upSet f) (downSet f) (t + c) := by
  unfold Switches
  rw [← map_add_nhdsLT t c, ← map_add_nhdsGT t c, frequently_map, frequently_map]
  exact and_congr (frequently_congr (Eventually.of_forall fun s => by
    rw [hb]; exact (sides_translate hf hf' hfr _).1))
    (frequently_congr (Eventually.of_forall fun s => by
      rw [hb]; exact (sides_translate hf hf' hfr _).2))

/-- Under a stationary shift translating both paths by the same amount with a nonzero real
component, a directed switch with no reverse switch has probability zero. -/
theorem measure_no_stationary_switch {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f b : Ω → ℝ → ℂ}
    (hf : ∀ ω, ProperLine (f ω)) (hb : ∀ ω, Continuous (b ω))
    (harc : ∀ ω u v, u < v → ¬ b ω '' Icc u v ⊆ range (f ω))
    (hfm : ∀ q : ℚ, Measurable fun ω => f ω q) (hbm : Measurable (Function.uncurry b))
    (hrev : ∀ ω t, b ω t ∈ range (f ω) → ¬ Switches (b ω) (downSet (f ω)) (upSet (f ω)) t)
    {d : ℝ} (hd : d ≠ 0) (htrans : ∀ ω, ∃ (w : ℂ) (c : ℝ), w.re = d ∧
      range (f (T ω)) = (fun z => z + w) '' range (f ω) ∧ ∀ s, b (T ω) s = b ω (s + c) + w) :
    μ {ω | ∃ t, Switches (b ω) (upSet (f ω)) (downSet (f ω)) t} = 0 := by
  let E := {ω | ∃ t, Switches (b ω) (upSet (f ω)) (downSet (f ω)) t}
  have hbm' (q : ℚ) : Measurable (fun ω => b ω q) :=
    hbm.comp (measurable_id.prodMk measurable_const)
  have hE : MeasurableSet E := measurableSet_exists_switch hf hb harc hfm hbm'
  have he : T ⁻¹' E = E := by
    ext ω
    change (∃ t, Switches (b (T ω)) (upSet (f (T ω))) (downSet (f (T ω))) t) ↔
      (∃ t, Switches (b ω) (upSet (f ω)) (downSet (f ω)) t)
    obtain ⟨w, c, -, hfr, hbr⟩ := htrans ω
    have hs := switches_translate (hf ω) (hf (T ω)) hfr hbr
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t + c, (hs t).1 ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨t - c, (hs (t - c)).2 (by simpa only [sub_add_cancel] using ht)⟩
  obtain ⟨X, hXm, hX⟩ := exists_measurable_switchCoord hf hb harc hfm hbm hrev
  apply measure_eq_zero_of_equivariant hT hE he hXm hd
  filter_upwards [ae_restrict_mem hE] with ω hω
  obtain ⟨t, ht⟩ := hω
  obtain ⟨w, c, hw, hfr, hbr⟩ := htrans ω
  have ht' := (switches_translate (hf ω) (hf (T ω)) hfr hbr (t - c)).2
    (by simpa only [sub_add_cancel] using ht)
  rw [hX (T ω) (t - c) ht', hX ω t ht, hbr, sub_add_cancel, Complex.add_re, hw]

private theorem switches_reverse_time {b : ℝ → ℂ} {S U : Set ℂ} (t : ℝ) :
    Switches (fun s => b (-s)) S U t ↔ Switches b U S (-t) := by
  let N := Homeomorph.neg ℝ
  have hl := N.isEmbedding.map_nhdsWithin_eq (Iio t) t
  have hr := N.isEmbedding.map_nhdsWithin_eq (Ioi t) t
  change Filter.map (fun s : ℝ => -s) (𝓝[<] t) = 𝓝[(fun s : ℝ => -s) '' Iio t] (-t) at hl
  change Filter.map (fun s : ℝ => -s) (𝓝[>] t) = 𝓝[(fun s : ℝ => -s) '' Ioi t] (-t) at hr
  have hI : (fun s : ℝ => -s) '' Iio t = Ioi (-t) := by
    ext u
    simp only [mem_image, mem_Iio, mem_Ioi]
    exact ⟨fun ⟨v, hv, he⟩ => by linarith, fun hu => ⟨-u, by linarith, neg_neg _⟩⟩
  have hJ : (fun s : ℝ => -s) '' Ioi t = Iio (-t) := by
    ext u
    simp only [mem_image, mem_Iio, mem_Ioi]
    exact ⟨fun ⟨v, hv, he⟩ => by linarith, fun hu => ⟨-u, by linarith, neg_neg _⟩⟩
  rw [hI] at hl
  rw [hJ] at hr
  unfold Switches
  rw [← hr, ← hl, frequently_map, frequently_map, and_comm]

/-- If the opposite direction is excluded, the reverse directed switch also has probability zero
under the common stationary displacement. -/
theorem measure_no_stationary_reverseSwitch {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f b : Ω → ℝ → ℂ}
    (hf : ∀ ω, ProperLine (f ω)) (hb : ∀ ω, Continuous (b ω))
    (harc : ∀ ω u v, u < v → ¬ b ω '' Icc u v ⊆ range (f ω))
    (hfm : ∀ q : ℚ, Measurable fun ω => f ω q) (hbm : Measurable (Function.uncurry b))
    (hfor : ∀ ω t, b ω t ∈ range (f ω) → ¬ Switches (b ω) (upSet (f ω)) (downSet (f ω)) t)
    {d : ℝ} (hd : d ≠ 0) (htrans : ∀ ω, ∃ (w : ℂ) (c : ℝ), w.re = d ∧
      range (f (T ω)) = (fun z => z + w) '' range (f ω) ∧ ∀ s, b (T ω) s = b ω (s + c) + w) :
    μ {ω | ∃ t, Switches (b ω) (downSet (f ω)) (upSet (f ω)) t} = 0 := by
  let B := fun (ω : Ω) (s : ℝ) => b ω (-s)
  have hB : ∀ ω, Continuous (B ω) := fun ω => (hb ω).comp continuous_neg
  have hA : ∀ ω u v, u < v → ¬ B ω '' Icc u v ⊆ range (f ω) := by
    intro ω u v huv himg
    apply harc ω (-v) (-u) (by linarith)
    rintro _ ⟨s, hs, rfl⟩
    exact himg ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp [B]⟩
  have hBm : Measurable (Function.uncurry B) := hbm.comp (measurable_fst.prodMk measurable_snd.neg)
  have hR (ω : Ω) (t : ℝ) (ht : B ω t ∈ range (f ω)) :
      ¬ Switches (B ω) (downSet (f ω)) (upSet (f ω)) t := by
    intro hs
    exact hfor ω (-t) ht ((switches_reverse_time t).1 hs)
  have htr (ω : Ω) : ∃ (w : ℂ) (c : ℝ), w.re = d ∧
      range (f (T ω)) = (fun z => z + w) '' range (f ω) ∧ ∀ s, B (T ω) s = B ω (s + c) + w := by
    obtain ⟨w, c, hw, hrange, hs⟩ := htrans ω
    refine ⟨w, -c, hw, hrange, fun s => ?_⟩
    dsimp only [B]
    rw [hs, neg_add, neg_neg]
  have hE : {ω | ∃ t, Switches (B ω) (upSet (f ω)) (downSet (f ω)) t} =
      {ω | ∃ t, Switches (b ω) (downSet (f ω)) (upSet (f ω)) t} := by
    ext ω
    simp only [mem_ofPred_eq, B, switches_reverse_time]
    exact ⟨fun ⟨t, ht⟩ => ⟨-t, ht⟩, fun ⟨t, ht⟩ => ⟨-t, by simpa only [neg_neg] using ht⟩⟩
  rw [← hE]
  exact measure_no_stationary_switch hT hf hB hA hfm hBm hR hd htr

end IGBlueprint.Lib.N29_1
