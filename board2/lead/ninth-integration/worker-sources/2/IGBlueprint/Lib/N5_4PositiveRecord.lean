import IGBlueprint.Lib.N5_4BufferedEvents
import IGBlueprint.Lib.N5_4ReferenceHeights

/-! A positive direct reference landing already lies in a single
buffered observation with matching real contacts. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric MeasureTheory Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N5_4

theorem positive_reference_record {k r b e : ℝ} (hk : flowing k)
    (hr : r ∈ Ioo (crit k) (avoid k)) (hb : 0 < b) (he : 0 < e) (heb : e < b/2) :
    let I := Ioo (-e) e ∪ Ioo (b-e) (b+e)
    let K := realPt '' Icc (b-e/2) (b+e/2)
    ∃ n : ℕ, Positive (chordal k (.one .right (b/2) r))
        {c | CLQ K (pt '' innerRecord I n) ∅ c} ∧
      (points (observation I n)).Nonempty := by
  intro I K
  let L := Ioo (b-e/2) (b+e/2)
  let μ := chordal k (.one .right (b/2) r)
  have hLI : L ⊆ I := fun t ht => Or.inr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hL : realPt '' L ⊆ K := image_mono Ioo_subset_Icc_self
  have hKI : Icc (b-e/2) (b+e/2) ⊆ I := fun t ht =>
    Or.inr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hI : IsOpen I := isOpen_Ioo.union isOpen_Ioo
  have hIc : Iᶜ.Nonempty := ⟨b+2*e,by
    rintro (h | h) <;> linarith [h.2]⟩
  have h0I : 0 ∈ I := Or.inl ⟨by linarith,he⟩
  have hpos := reference_direct_positive hk (half_pos hb) hr isOpen_Ioo
    (show L.Nonempty from ⟨b,by constructor <;> linarith⟩)
    (show L ⊆ Ioi (b/2) from fun t ht => by
      change b/2 < t
      linarith [ht.1])
  have hstart : ∀ᵐ c ∂μ, c.start = pt 0 :=
    N4_3Start.ae_start hk.1 (reference_ready (r := r) (half_pos hb)).1
      (PathMeasurable.aemeasurable_path hk.1 (reference_ready (r := r) (half_pos hb)).1)
  let A (n : ℕ) : Set Curve := {c | CLQ K (pt '' innerRecord I n) ∅ c}
  have hAm (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_CLQ K (pt '' innerRecord I n) ∅
      (((isCompact_innerRecord I n).image OnePoint.continuous_coe).isClosed)
  obtain ⟨B,hBm,hB,hBp⟩ := hpos
  have hBU : B ≤ᵐ[μ] ⋃ n, A n := by
    filter_upwards [hstart] with c hc hBc
    obtain ⟨n,hn⟩ := direct_prefix_record hI hIc h0I hLI hL hc (hB hBc)
    exact mem_iUnion.2 ⟨n,hn⟩
  have hposU : Positive μ (⋃ n, A n) :=
    ⟨_,MeasurableSet.iUnion hAm,subset_rfl,hBp.trans_le (measure_mono_ae hBU)⟩
  obtain ⟨n,hn⟩ := positive_of_iUnion hAm hposU
  have hKc : IsCompact K := isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have hKn : K.Nonempty := ⟨realPt b,b,by constructor <;> linarith,rfl⟩
  obtain ⟨D,hDm,hD,hDpos⟩ := hn
  obtain ⟨c,hc⟩ := nonempty_of_measure_ne_zero hDpos.ne'
  obtain ⟨t,ht,hland,hT,hU,-⟩ := confinedLanding_of_clq hKc.isClosed hKn
    (subset_rfl : K ⊆ realPt '' Icc (b-e/2) (b+e/2))
    ((isCompact_innerRecord I n).image OnePoint.continuous_coe).isClosed subset_rfl
    isOpen_empty subset_rfl (hD hc)
  have hmid : c.run (t/2) ∈ half := by
    by_contra h
    exact hU (t/2) ⟨by linarith [ht.1],by linarith [ht.1]⟩ h
  have hmidT := hT ⟨t/2,⟨by linarith [ht.1],by linarith [ht.1]⟩,rfl⟩
  obtain ⟨z,hz,hze⟩ := hmid
  obtain ⟨u,hu,hue⟩ := hmidT
  have hzu : z = u := OnePoint.coe_injective (hze.trans hue.symm)
  exact ⟨n,⟨D,hDm,hD,hDpos⟩,⟨z,(observation_contacts I n).2.2.2 ⟨hzu.symm ▸ hu,hz⟩⟩⟩

/-- Both the actual field-law comparison and a positive reference
success event use the same bounded observation. -/
theorem positive_matched_reference {w : Word} {k r b e : ℝ} (hk : flowing k)
    (hr : r ∈ Ioo (crit k) (avoid k)) (hb : 0 < b) (he : 0 < e) (heb : e < b/2)
    {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f H) (hi : InjOn f QuantumZipper.Hbar)
    (hc : ContinuousOn f QuantumZipper.Hbar) (hm : MapsTo f H H) (ha : Lift H f a)
    (hreal : ∀ t ∈ Ioo (-e) e ∪ Ioo (b-e) (b+e), (f t).im = 0)
    (harg : ∀ t ∈ Ioo (-e) e ∪ Ioo (b-e) (b+e), Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0))
    (hmatch : ∀ t ∈ Ioo (-e) e ∪ Ioo (b-e) (b+e), t ≠ 0 →
      (f t).re ∉ w.marks ∧ t ∉ (Word.one .right (b/2) r).marks ∧
        w.heights k (f t).re = (Word.one .right (b/2) r).heights k t) :
    let I := Ioo (-e) e ∪ Ioo (b-e) (b+e)
    let K := realPt '' Icc (b-e/2) (b+e/2)
    ∃ n : ℕ, Positive (chordal k (.one .right (b/2) r))
        {c | CLQ K (pt '' innerRecord I n) ∅ c} ∧
      Equivalent ((w.field k).map (coordField (observation I n) f a (chi k)))
        (((Word.one .right (b/2) r).field k).map (restrictField (observation I n))) := by
  intro I K
  obtain ⟨n,hpos,hne⟩ := positive_reference_record hk hr hb he heb
  obtain ⟨hO,hOc,hcontacts,-⟩ := observation_contacts I n
  exact ⟨n,hpos,equivalent_buffered_fields hf hi hc hm ha
    (isOpen_Ioo.union isOpen_Ioo) hreal harg hmatch hO hOc hne hcontacts⟩

end IGBlueprint.Lib.N5_4
