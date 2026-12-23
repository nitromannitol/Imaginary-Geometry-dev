import IGBlueprint.Lib.N46_2FinMeaA
import IGBlueprint.Lib.N3_2Select

/-!
# Node 46.2: the slit chart is a Borel function of the arc

`tameSet`: Borel conditions on an arc, a map of the closed half-plane and a holomorphic function which say that the map
is the normalized chart (`tame_of_mem`, `mem_of_tame`). `exists_tameChart`: hence a Borel chart, by Lusin separation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (BankMap BankDomain UpperMap ChartData upperPt wallPt fillChart upperVal fill_at fill_cont all_open all_closed closed_hits analytic_closed continuous_upperPt continuous_wallPt)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
local instance : LocallyCompactSpace H := N1_1.isOpen_H.locallyCompactSpace

/-- The upper half of the unit circle. -/
def rimPt (t : unitInterval) : BankDomain := ⟨pt (cis (Real.pi * t)), pt_mem_closure (by
  unfold cis
  rw [Complex.exp_ofReal_mul_I_im]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
    (mul_le_of_le_one_right Real.pi_pos.le t.2.2))⟩

theorem continuous_rimPt : Continuous rimPt := by
  refine (OnePoint.continuous_coe.comp ?_).subtype_mk _
  unfold cis; fun_prop

abbrev OffDiag := {q : H × H // q.1 ≠ q.2}

def tameSet : Set ChartData :=
  {w | Function.Injective w.1 ∧ w.1 0 = pole ∧ pt 0 ∉ range w.1 ∧
    DifferentiableOn ℂ (upperVal w.2.2) H ∧
    (∀ z : H, w.2.1 (upperPt z) = pt (w.2.2 z)) ∧
    (∀ z : H, w.2.1 (upperPt z) ∉ range w.1) ∧
    (∀ t : ℝ, w.2.1 (wallPt t) ∈ range w.1) ∧
    w.2.1 (wallPt 0) = w.1 0 ∧
    w.2.1 ⟨pole,N17_2Chart.pole_mem⟩ = w.1 1 ∧
    (∀ q : OffDiag, w.2.2 q.1.1 ≠ w.2.2 q.1.2) ∧
    pt 0 ∈ range (fun t => w.2.1 (rimPt t))}

theorem raw_injective : MeasurableSet {f : RawCurve | Function.Injective f} := by
  have ho : IsOpen {p : unitInterval × unitInterval | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  let : LocallyCompactSpace {p : unitInterval × unitInterval | p.1 ≠ p.2} := ho.locallyCompactSpace
  have he : {f : RawCurve | Function.Injective f} =
      {f : RawCurve | ∀ p : {p : unitInterval × unitInterval | p.1 ≠ p.2}, f p.val.1 ≠ f p.val.2} := by
    ext f
    exact ⟨fun h p e => p.2 (h e), fun h a b e => by_contra fun hn => h ⟨(a, b), hn⟩ e⟩
  rw [he]
  refine all_open (isOpen_ne_fun ?_ ?_)
  · exact continuous_fst.eval (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  · exact continuous_fst.eval (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))

theorem tameSet_borel : MeasurableSet tameSet := by
  have ho : IsOpen {q : H × H | q.1 ≠ q.2} := isOpen_ne_fun continuous_fst continuous_snd
  let : LocallyCompactSpace OffDiag := ho.locallyCompactSpace
  have h0 : Continuous fun w : ChartData => w.2.1 := by fun_prop
  unfold tameSet
  simp only [ofPred_and]
  refine (raw_injective.preimage measurable_fst).inter
    ((isClosed_eq (by fun_prop) continuous_const).measurableSet.inter ((IsOpen.measurableSet ?_).inter
    ((analytic_closed.measurableSet.preimage measurable_snd.snd).inter
      ((all_closed ?_).inter ((all_open ?_).inter ((all_closed ?_).inter
        ((isClosed_eq (by fun_prop) (by fun_prop)).measurableSet.inter
          ((isClosed_eq (by fun_prop) (by fun_prop)).measurableSet.inter
            ((all_open ?_).inter (closed_hits ?_ continuous_const).measurableSet)))))))))
  · exact (closed_hits (f := fun w : ChartData => w.1) (g := fun _ => pt 0) (by fun_prop) (by fun_prop)).isOpen_compl
  · intro z
    exact isClosed_eq (by fun_prop) (OnePoint.continuous_coe.comp (by fun_prop))
  · exact (closed_hits (f := fun w : ChartData × H => w.1.1)
      (g := fun w => w.1.2.1 (upperPt w.2)) (by fun_prop) (by fun_prop)).isOpen_compl
  · intro t
    exact closed_hits (f := fun w : ChartData => w.1) (g := fun w => w.2.1 (wallPt t)) (by fun_prop) (by fun_prop)
  · refine isOpen_ne_fun ?_ ?_
    · exact (continuous_snd.comp (continuous_snd.comp continuous_fst)).eval
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    · exact (continuous_snd.comp (continuous_snd.comp continuous_fst)).eval
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  · exact (h0.comp continuous_fst).eval (continuous_rimPt.comp continuous_snd)

theorem tame_of_mem {w : ChartData} (h : w ∈ tameSet) : Tame w.1 (fillChart w.2.1) := by
  obtain ⟨r, F, G⟩ := w
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ⊢
  have hfu : ∀ z (hz : z ∈ H), fillChart F (pt z) = pt (G ⟨z, hz⟩) := fun z hz =>
    (fill_at F (upperPt ⟨z, hz⟩).2).trans (h5 ⟨z, hz⟩)
  have hfn : ∀ z (_ : z ∈ H), fillChart F (pt z) ∉ range r := fun z hz h => h6 ⟨z, hz⟩ (by
    rw [← fill_at F (upperPt ⟨z, hz⟩).2]; exact h)
  have hfr : ∀ t : ℝ, fillChart F (realPt t) ∈ range r := fun t => by
    have := h7 t
    rwa [← show fillChart F (realPt t) = F (wallPt t) from fill_at F (wallPt t).2] at this
  have hfp : fillChart F pole = r 1 := (fill_at F N17_2Chart.pole_mem).trans h9
  have hf0 : fillChart F (pt 0) = r 0 := by
    have : fillChart F (realPt 0) = r 0 := (fill_at F (wallPt 0).2).trans h8
    simpa [realPt] using this
  have hco := N74_1Full.isConnected_compl_trace (ofRaw_simple h1)
  rw [N15_3G1Cut.trace_ofRaw] at hco
  have hUo : IsOpen (range r)ᶜ := (isCompact_range r.continuous).isClosed.isOpen_compl
  have hGi : InjOn (upperVal G) H := fun a ha b hb hab => by
    by_contra hne
    refine h10 ⟨(⟨a, ha⟩, ⟨b, hb⟩), fun h => hne (congrArg Subtype.val h)⟩ ?_
    rwa [upperVal, dite_eq_left ha, upperVal, dite_eq_left hb] at hab
  have himg : fillChart F '' half = pt '' (upperVal G '' H) := by
    rw [half, image_image, image_image]
    refine image_congr fun z hz => ?_
    rw [hfu z hz, upperVal, dite_eq_left hz]
  have hop : IsOpen (fillChart F '' half) := by
    rw [himg]
    exact OnePoint.isOpenMap_coe _
      (QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H h4 hGi QuantumZipper.isOpen_H subset_rfl)
  have hmaps : MapsTo (fillChart F) half (range r)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩; exact hfn z hz
  have hsurj : (range r)ᶜ ⊆ fillChart F '' half := by
    refine hco.isPreconnected.subset_of_closure_inter_subset hop ?_ ?_
    · have hi : (Complex.I : ℂ) ∈ H := by show 0 < Complex.I.im; simp
      exact ⟨_, hmaps ⟨_, hi, rfl⟩, ⟨_, ⟨_, hi, rfl⟩, rfl⟩⟩
    · rintro x ⟨hx, hxr⟩
      have h12 : closure (fillChart F '' half) ⊆ fillChart F '' closure half :=
        closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn (fill_cont F)).isClosed
      obtain ⟨p, hp, rfl⟩ := h12 hx
      rcases N13_1Fin.shut_cases hp with h | h | h | ⟨s, y, -, h⟩
      · exact absurd ⟨1, by rw [h, hfp]⟩ hxr
      · exact ⟨p, h, rfl⟩
      · exact absurd ⟨0, by rw [h, hf0]⟩ hxr
      · exact absurd (h ▸ hfr (s.sign * y)) hxr
  refine ⟨⟨⟨⟨HydroBdry.isRegion_half', ⟨hUo, hco⟩, ⟨hmaps, ?_, hsurj⟩, (fill_cont F).mono subset_closure, ?_⟩, fill_cont F⟩, hf0, hfp⟩, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [hfu a ha, hfu b hb] at hab
    have := hGi ha hb (by rw [upperVal, dite_eq_left ha, upperVal, dite_eq_left hb]; exact OnePoint.coe_injective hab)
    rw [this]
  · rintro z hz -
    have hz' : z ∈ H := N17_2Chart.mem_half.1 hz
    refine ((h4 z hz').differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz')).congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz'] with v hv
    show value (fillChart F (pt v)) = _
    rw [hfu v hv]; exact (N3_2.upper_on G ⟨v, hv⟩).symm
  · obtain ⟨t, ht⟩ := h11
    have ht' : fillChart F (pt (cis (Real.pi * t))) = pt 0 := (fill_at F (rimPt t).2).trans ht
    refine ⟨cis (Real.pi * t), ?_, N74_1Full.norm_cis' _, ht'⟩
    show 0 < (cis (Real.pi * t)).im
    have him : 0 ≤ (cis (Real.pi * t)).im := by
      unfold cis
      rw [Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
        (mul_le_of_le_one_right Real.pi_pos.le t.2.2)
    refine lt_of_le_of_ne him fun h0 => h3 ?_
    have h13 : cis (Real.pi * t) = ((cis (Real.pi * t)).re : ℂ) := Complex.ext rfl h0.symm
    rw [← ht', h13]; exact hfr _

theorem mem_of_tame {r : RawCurve} (hr : Function.Injective r) (h0 : r 0 = pole) (hp : pt 0 ∉ range r)
    {f : SphereMap} (hf : Tame r f) : ∃ (F : BankMap) (G : UpperMap), (r, F, G) ∈ tameSet ∧
      EqOn (fillChart F) f (closure half) := by
  have hU : pole ∉ (range r)ᶜ := fun h => h ⟨0, h0⟩
  have hc := N13_1Fin.cc_conformal hU hf.chart
  let F : BankMap := ⟨_, continuousOn_iff_continuous_domRestrict.1 hf.chart.1.2⟩
  let G : UpperMap := ⟨_, continuousOn_iff_continuous_domRestrict.1 hc.1.continuousOn⟩
  have hG : ∀ z : H, G z = localCoord f z := fun z => rfl
  have hF : ∀ z : BankDomain, F z = f z := fun z => rfl
  refine ⟨F, G, ⟨hr, h0, hp, ?_, fun z => ?_, fun z => ?_, fun t => ?_, ?_, ?_, fun q hq => ?_, ?_⟩, fun z hz => fill_at F hz⟩
  · exact hc.1.congr fun z hz => dite_eq_left hz
  · exact N13_1Fin.cc_pt hU hf.chart z.2
  · exact hf.chart.1.1.2.2.1.mapsTo ⟨z, z.2, rfl⟩
  · show f (pt t) ∈ range r
    by_cases h : f (pt t) = pole
    · rw [h]; exact ⟨0, h0⟩
    · exact not_not.1 (slit_real hf.chart.1 h)
  · show f (realPt 0) = r 0
    rw [← hf.chart.2.1]; simp [realPt]
  · exact hf.chart.2.2
  · exact q.2 (Subtype.ext (hc.2.2.1 q.1.1.2 q.1.2.2 hq))
  · obtain ⟨z, hz, h1, h2⟩ := hf.norm
    have hzi : 0 < z.im := hz
    have ha : z.arg ∈ Icc 0 Real.pi := ⟨Complex.arg_nonneg_iff.2 hzi.le, Complex.arg_le_pi z⟩
    refine ⟨⟨z.arg / Real.pi, div_nonneg ha.1 Real.pi_pos.le, (div_le_one Real.pi_pos).2 ha.2⟩, ?_⟩
    show f (pt (cis (Real.pi * (z.arg / Real.pi)))) = pt 0
    rw [mul_div_cancel₀ _ Real.pi_pos.ne']
    have h3 := Complex.norm_mul_exp_arg_mul_I z
    rw [h1, Complex.ofReal_one, one_mul] at h3
    unfold cis; rw [h3, h2]

/-- **A Borel choice of the normalized chart.** -/
theorem exists_tameChart : ∃ g : RawCurve → BankMap, Measurable g ∧
    ∀ (r : RawCurve) (f : SphereMap), Function.Injective r → r 0 = pole → pt 0 ∉ range r → Tame r f →
      EqOn (fillChart (g r)) f (closure half) := by
  obtain ⟨g, hg, h⟩ := AeFactor.exists_factor (ψ := fun r : RawCurve => Classical.epsilon fun F : BankMap =>
      Tame r (fillChart F)) (measurable_fst : Measurable fun w : ChartData => w.1)
    (measurable_snd.fst : Measurable fun w : ChartData => w.2.1) tameSet_borel fun w hw => by
      have h1 := tame_of_mem hw
      have h2 : Tame w.1 (fillChart (Classical.epsilon fun F : BankMap => Tame w.1 (fillChart F))) :=
        Classical.epsilon_spec (p := fun F : BankMap => Tame w.1 (fillChart F)) ⟨w.2.1, h1⟩
      exact ContinuousMap.ext fun z => (fill_at _ z.2).symm.trans
        ((h1.unique hw.1 hw.2.1 h2 z.2).trans (fill_at _ z.2))
  refine ⟨g, hg, fun r f hr h0 hp hf => ?_⟩
  obtain ⟨F, G, h1, h2⟩ := mem_of_tame hr h0 hp hf
  have h3 : F = g r := h _ h1
  rw [← h3]; exact h2

end IGBlueprint.Lib.N46_2Fin
