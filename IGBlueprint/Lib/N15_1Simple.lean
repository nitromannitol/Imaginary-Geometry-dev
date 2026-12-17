import IGBlueprint.CounterBands
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N1_2Axis
import IGBlueprint.Lib.N1_2Mark

/-!
# Node 15.1 (A): no simple piece, the deterministic step

IG.tex 7089-7100. A time interval of the chord inside a simple arc is impossible:

* `exists_return`: a continuous real function with equal values at the ends of an interval
  revisits, on a positive subinterval `[a, b]`, only values taken on `[t₁, a]`;
* in the arc coordinate this turns a repeat of the curve into a positive interval in the old
  range, so under strict growth (`GrowsOff`) the motion in a simple arc is injective;
* at a rational time `s` inside the interval whose point is off the earlier range and off `E`
  (there is one by strict growth), an early return to the past or to `E` (`ReturnsEarly`) is a
  repeat inside the interval, which is impossible.

`noSimplePiece_of`: `GrowsOff E c → ReturnsEarly E c → NoSimplePiece c` for a closed `E`, and
`no_simple_piece_of_paths` for the chordal laws with `E` the closed real line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N15_1

open IGBlueprint

/-! ### A return lemma for real functions -/

theorem up_return {g : ℝ → ℝ} {t₁ t₂ : ℝ} (hg : ContinuousOn g (Icc t₁ t₂))
    (h12 : g t₁ = g t₂) {m : ℝ} (hm : m ∈ Icc t₁ t₂) (hgm : g t₁ < g m) :
    ∃ a b, t₁ ≤ a ∧ a < b ∧ b ≤ t₂ ∧ g '' Icc a b ⊆ g '' Icc t₁ a := by
  obtain ⟨m', hm', hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨m, hm⟩ hg
  have hmax' : ∀ x ∈ Icc t₁ t₂, g x ≤ g m' := fun x hx => isMaxOn_iff.1 hmax x hx
  have hgm' : g t₁ < g m' := hgm.trans_le (hmax' m hm)
  have hSc : IsClosed (Icc m' t₂ ∩ g ⁻¹' Iic (g t₁)) :=
    (hg.mono (Icc_subset_Icc hm'.1 le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  have ht₂S : t₂ ∈ Icc m' t₂ ∩ g ⁻¹' Iic (g t₁) := ⟨⟨hm'.2, le_rfl⟩, le_of_eq h12.symm⟩
  have hbdd : BddBelow (Icc m' t₂ ∩ g ⁻¹' Iic (g t₁)) := ⟨m', fun x hx => hx.1.1⟩
  have hbS : sInf (Icc m' t₂ ∩ g ⁻¹' Iic (g t₁)) ∈ Icc m' t₂ ∩ g ⁻¹' Iic (g t₁) :=
    hSc.csInf_mem ⟨t₂, ht₂S⟩ hbdd
  set b := sInf (Icc m' t₂ ∩ g ⁻¹' Iic (g t₁)) with hb
  have hgb1 : g b ≤ g t₁ := hbS.2
  have hmb : m' < b := by
    rcases hbS.1.1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hgb1
      linarith
  have hbelow : ∀ t, m' ≤ t → t < b → g t₁ < g t := by
    intro t ht1 ht2
    by_contra hcon
    push_neg at hcon
    have htS : t ∈ Icc m' t₂ ∩ g ⁻¹' Iic (g t₁) := ⟨⟨ht1, ht2.le.trans hbS.1.2⟩, hcon⟩
    exact absurd (csInf_le hbdd htS) (not_le.2 ht2)
  have hgb : g b = g t₁ := by
    refine le_antisymm hgb1 ?_
    by_contra hcon
    push_neg at hcon
    obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc' hmb.le
      (hg.mono (Icc_subset_Icc hm'.1 hbS.1.2)) ⟨hcon.le, hgm'.le⟩
    rcases ht.2.lt_or_eq with h | h
    · have := hbelow t ht.1 h
      linarith
    · rw [h] at hteq
      linarith
  refine ⟨m', b, hm'.1, hmb, hbS.1.2, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hlow : g t₁ ≤ g t := by
    rcases ht.2.lt_or_eq with h | h
    · exact (hbelow t ht.1 h).le
    · rw [h, hgb]
  have hup : g t ≤ g m' := hmax' t ⟨hm'.1.trans ht.1, ht.2.trans hbS.1.2⟩
  exact intermediate_value_Icc hm'.1 (hg.mono (Icc_subset_Icc le_rfl hm'.2)) ⟨hlow, hup⟩

/-- **Return lemma.** -/
theorem exists_return {g : ℝ → ℝ} {t₁ t₂ : ℝ} (hlt : t₁ < t₂) (hg : ContinuousOn g (Icc t₁ t₂))
    (h12 : g t₁ = g t₂) :
    ∃ a b, t₁ ≤ a ∧ a < b ∧ b ≤ t₂ ∧ g '' Icc a b ⊆ g '' Icc t₁ a := by
  by_cases hup : ∃ m ∈ Icc t₁ t₂, g t₁ < g m
  · obtain ⟨m, hm, hgm⟩ := hup
    exact up_return hg h12 hm hgm
  by_cases hdn : ∃ m ∈ Icc t₁ t₂, g m < g t₁
  · obtain ⟨m, hm, hgm⟩ := hdn
    obtain ⟨a, b, ha, hab, hb, hsub⟩ := up_return (g := fun t => -g t) hg.neg
      (by simp only [h12]) hm (by simpa using hgm)
    refine ⟨a, b, ha, hab, hb, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨t', ht', he⟩ := hsub ⟨t, ht, rfl⟩
    exact ⟨t', ht', by simpa using he⟩
  push_neg at hup hdn
  refine ⟨t₁, t₂, le_rfl, hlt, le_rfl, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t₁, left_mem_Icc.2 le_rfl, le_antisymm (hdn t ht) (hup t ht)⟩

/-! ### Traces of parts -/

theorem trace_part (c : Curve) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (c.part u v).trace = c.run '' Icc u v := by
  have hmaps : MapsTo (fun s : ℝ => u + (v - u) * s) unitInterval unitInterval := by
    intro s hs
    have h1 : 0 ≤ (v - u) * s := mul_nonneg (by linarith) hs.1
    have h2 : (v - u) * s ≤ v - u := mul_le_of_le_one_right (by linarith) hs.2
    exact ⟨by linarith, by linarith⟩
  have hf : ContinuousOn (fun s : ℝ => c.run (u + (v - u) * s)) unitInterval :=
    (N1_2.continuousOn_run c).comp
      (by fun_prop : Continuous fun s : ℝ => u + (v - u) * s).continuousOn hmaps
  have hcont : Continuous fun s : unitInterval => c.run (u + (v - u) * s) :=
    hf.comp_continuous continuous_subtype_val fun s => s.2
  have e : c.part u v = Curve.ofRaw ⟨fun s : unitInterval => c.run (u + (v - u) * s), hcont⟩ := by
    show Curve.ofRaw _ = _
    congr 1
    ext s
    exact N1_2.ofFun_spec hf s
  rw [e, N15_3G1Cut.trace_ofRaw]
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    have h1 : 0 ≤ (v - u) * s := mul_nonneg (by linarith) s.2.1
    have h2 : (v - u) * s ≤ v - u := mul_le_of_le_one_right (by linarith) s.2.2
    exact ⟨u + (v - u) * s, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    rcases huv.lt_or_eq with h | h
    · have hpos : 0 < v - u := by linarith
      have hne : v - u ≠ 0 := hpos.ne'
      refine ⟨⟨(t - u) / (v - u), div_nonneg (by linarith [ht.1]) hpos.le,
        (div_le_one hpos).2 (by linarith [ht.2])⟩, ?_⟩
      show c.run (u + (v - u) * ((t - u) / (v - u))) = c.run t
      have e2 : (v - u) * ((t - u) / (v - u)) = t - u := by field_simp
      rw [e2]
      congr 1
      ring
    · refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_⟩
      show c.run (u + (v - u) * 0) = c.run t
      have htu : t = u := le_antisymm (by rw [h]; exact ht.2) ht.1
      rw [htu, mul_zero, add_zero]

/-! ### The deterministic step -/

/-- **Strict growth off `E`**: no positive time interval lies in the earlier range together
with `E`. -/
def GrowsOff (E : Set Sph) (c : Curve) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b < 1 → ¬ c.run '' Icc a b ⊆ c.run '' Icc 0 a ∪ E

/-- **Early return**: after every rational time the curve meets its past or `E` arbitrarily
soon. -/
def ReturnsEarly (E : Set Sph) (c : Curve) : Prop :=
  ∀ s : ℚ, 0 < (s : ℝ) → (s : ℝ) < 1 → ∀ ε : ℝ, 0 < ε →
    ∃ r ∈ Ioo (s : ℝ) (s + ε), c.run r ∈ c.run '' Icc 0 (s : ℝ) ∪ E

/-- **No simple piece** from strict growth and early return. -/
theorem noSimplePiece_of {E : Set Sph} (hE : IsClosed E) {c : Curve} (hG : GrowsOff E c)
    (hR : ReturnsEarly E c) : NoSimplePiece c := by
  intro u v hu huv hv d hd hsub
  rw [trace_part c hu huv.le hv.le] at hsub
  have hc : ContinuousOn c.run (Icc u v) :=
    (N1_2.continuousOn_run c).mono (Icc_subset_Icc hu hv.le)
  -- the arc coordinate
  have hdcont : Continuous fun x : unitInterval => d.run x :=
    (N1_2.continuousOn_run d).comp_continuous continuous_subtype_val fun x => x.2
  have hdinj : Function.Injective fun x : unitInterval => d.run x :=
    fun x y h => Subtype.ext (hd x.2 y.2 h)
  have hemb : Topology.IsEmbedding fun x : unitInterval => d.run x :=
    (hdcont.isClosedEmbedding hdinj).isEmbedding
  have hex : ∀ t, ∃ x : unitInterval, t ∈ Icc u v → d.run x = c.run t := fun t => by
    by_cases ht : t ∈ Icc u v
    · obtain ⟨x, hx, he⟩ := hsub ⟨t, ht, rfl⟩
      exact ⟨⟨x, hx⟩, fun _ => he⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose G hGs using hex
  have hGc : ContinuousOn G (Icc u v) := by
    rw [hemb.continuousOn_iff]
    exact hc.congr fun t ht => hGs t ht
  have hgc : ContinuousOn (fun t => (G t : ℝ)) (Icc u v) :=
    continuous_subtype_val.comp_continuousOn hGc
  have hcg : ∀ t ∈ Icc u v, ∀ t' ∈ Icc u v, (G t : ℝ) = G t' → c.run t = c.run t' := by
    intro t ht t' ht' h
    rw [← hGs t ht, ← hGs t' ht', Subtype.ext h]
  -- injectivity on the interval
  have key : ∀ t₁ ∈ Icc u v, ∀ t₂ ∈ Icc u v, t₁ < t₂ → c.run t₁ = c.run t₂ → False := by
    intro t₁ ht₁ t₂ ht₂ hlt he
    have hGe : G t₁ = G t₂ :=
      hdinj (show d.run (G t₁) = d.run (G t₂) by rw [hGs t₁ ht₁, hGs t₂ ht₂, he])
    obtain ⟨a, b, ha, hab, hb, hsub'⟩ := exists_return hlt
      (hgc.mono (Icc_subset_Icc ht₁.1 ht₂.2)) (congrArg Subtype.val hGe)
    apply hG a b (hu.trans (ht₁.1.trans ha)) hab (hb.trans_lt (ht₂.2.trans_lt hv))
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨t', ht', he'⟩ := hsub' ⟨t, ht, rfl⟩
    have htuv : t ∈ Icc u v := ⟨ht₁.1.trans (ha.trans ht.1), ht.2.trans (hb.trans ht₂.2)⟩
    have ht'uv : t' ∈ Icc u v := ⟨ht₁.1.trans ht'.1, ht'.2.trans (hab.le.trans (hb.trans ht₂.2))⟩
    exact Or.inl ⟨t', ⟨hu.trans (ht₁.1.trans ht'.1), ht'.2⟩, hcg t' ht'uv t htuv he'⟩
  have hinj : InjOn c.run (Icc u v) := by
    intro t₁ ht₁ t₂ ht₂ he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key t₁ ht₁ t₂ ht₂ h he
    · exact key t₂ ht₂ t₁ ht₁ h he.symm
  -- a rational time off the earlier range and off `E`
  have hC0 : IsClosed (c.run '' Icc 0 u ∪ E) :=
    ((isCompact_Icc.image_of_continuousOn
      ((N1_2.continuousOn_run c).mono (Icc_subset_Icc le_rfl (huv.le.trans hv.le)))).isClosed).union
      hE
  have hO : IsOpen (Ioo u v ∩ c.run ⁻¹' (c.run '' Icc 0 u ∪ E)ᶜ) :=
    (hc.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hC0.isOpen_compl
  have hOne : (Ioo u v ∩ c.run ⁻¹' (c.run '' Icc 0 u ∪ E)ᶜ).Nonempty := by
    by_contra hemp
    have hm : ∀ t ∈ Ioo u v, c.run t ∈ c.run '' Icc 0 u ∪ E := fun t ht => by
      by_contra h
      exact hemp ⟨t, ht, h⟩
    apply hG u ((u + v) / 2) hu (by linarith) (by linarith)
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.lt_or_eq with h | h
    · exact hm t ⟨h, by linarith [ht.2]⟩
    · exact Or.inl ⟨u, ⟨hu, le_rfl⟩, by rw [h]⟩
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hO hOne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO (q : ℝ) hq
  have hq0 : 0 < (q : ℝ) := hu.trans_lt hq.1.1
  have hq1 : (q : ℝ) < 1 := hq.1.2.trans hv
  obtain ⟨r, hr, hrmem⟩ := hR q hq0 hq1 ε hε
  have hrO : r ∈ Ioo u v ∩ c.run ⁻¹' (c.run '' Icc 0 u ∪ E)ᶜ := by
    apply hball
    show dist r (q : ℝ) < ε
    rw [Real.dist_eq, abs_of_pos (by linarith [hr.1])]
    linarith [hr.2]
  apply hrO.2
  rcases hrmem with ⟨t, ht, he⟩ | hE'
  · by_cases htu : u ≤ t
    · exfalso
      have := hinj ⟨htu, ht.2.trans hq.1.2.le⟩ ⟨hq.1.1.le.trans hr.1.le, hrO.1.2.le⟩ he
      linarith [hr.1, ht.2]
    · exact Or.inl ⟨t, ⟨ht.1, (not_le.1 htu).le⟩, he⟩
  · exact Or.inr hE'

/-- The closed real line of the sphere. -/
def realClosure : Set Sph := closure (range realPt)

/-- **(A) from the two pathwise properties.** -/
theorem no_simple_piece_of_paths {K : ℝ}
    (h : ∀ w : Word, w.ready → ∀ᵐ c ∂chordal K w,
      GrowsOff realClosure c ∧ ReturnsEarly realClosure c) :
    ∀ w : Word, w.ready → ∀ᵐ c ∂chordal K w, NoSimplePiece c := fun w hw =>
  (h w hw).mono fun _ hc => noSimplePiece_of isClosed_closure hc.1 hc.2

end IGBlueprint.Lib.N15_1
