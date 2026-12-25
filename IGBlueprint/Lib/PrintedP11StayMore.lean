import IGBlueprint.Lib.PrintedP11Stay
import IGBlueprint.Lib.PrintedP11StayMoves
import IGBlueprint.Lib.PrintedP11Window
import IGBlueprint.Lib.PrintedP4Domain
import IGBlueprint.Lib.PrintedP4CoverHolds
import IGBlueprint.Lib.P4K4Rays
import IGBlueprint.Lib.N62_8FinPrSim
import IGBlueprint.Lib.N28_2ContactSplice
import IGBlueprint.Lib.N28_2RideCorr
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.RegularStarts

/-!
# IV 1.7: merged lines do not separate, further cases

arXiv 1302.4738v2, Theorem 1.7 (ii). Two starts inside the domain and a field without
singularity: `merged_stay_plane` and `merged_stay_window`, not repeated here.
`merged_stay_domain` speaks only of the lines of the pulled-back field in the half-plane, not of
their images in the domain.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric InteractingSLE
open scoped NNReal ENNReal Real unitInterval

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.PrintedIV.Domain
open IGBlueprint.Lib.N27_3 (Corr piece_eq_of_corr startField)
open IGBlueprint.Lib.N27_4Fin (Rides)
open IGBlueprint.Lib.N28_2Fin (IsPath)

/-- If `a` and `b` leave `(s, t)` along a common piece, the common piece reaches every later time of
`a` or every later time of `b`: the two agree until one of them ends. -/
def StayUntilOne (a b : Passage) : Prop :=
  ∀ s t, a.sameOut b s t →
    (∀ T ∈ a.I, ∃ u ∈ a.I, ∃ v ∈ b.I, T ≤ u ∧ s < u ∧ t < v ∧ a.piece s u = b.piece t v) ∨
    (∀ T ∈ b.I, ∃ u ∈ a.I, ∃ v ∈ b.I, T ≤ v ∧ s < u ∧ t < v ∧ a.piece s u = b.piece t v)

theorem StayUntilOne.symm {a b : Passage} (h : StayUntilOne a b) : StayUntilOne b a := by
  intro s t ⟨u, hu, v, hv, hsu, htv, he⟩
  rcases h t s ⟨v, hv, u, hu, htv, hsu, he.symm⟩ with h1 | h1
  · right
    intro T hT
    obtain ⟨u', hu', v', hv', h2, h3, h4, h5⟩ := h1 T hT
    exact ⟨v', hv', u', hu', h2, h4, h3, h5.symm⟩
  · left
    intro T hT
    obtain ⟨u', hu', v', hv', h2, h3, h4, h5⟩ := h1 T hT
    exact ⟨v', hv', u', hu', h2, h4, h3, h5.symm⟩

/-! ### Correspondences -/

/-- Two passages reading one path by increasing clocks correspond. -/
theorem corr_of_clocks {a b : Passage} {Γ : ℝ≥0 → ℂ} {α β : ℝ → ℝ≥0} {s u t w : ℝ}
    (hsu : s ≤ u) (htw : t ≤ w) (hα : StrictMonoOn α (Icc s u))
    (hαs : SurjOn α (Icc s u) (Icc (α s) (α u))) (hβ : StrictMonoOn β (Icc t w))
    (hβc : ContinuousOn β (Icc t w)) (h0 : α s = β t) (h1 : α u = β w)
    (ha : ∀ m ∈ Icc s u, a.pos m = Γ (α m)) (hb : ∀ n ∈ Icc t w, b.pos n = Γ (β n)) :
    ∃ φ, Corr a b s u t w φ := by
  have hβs : SurjOn β (Icc t w) (Icc (β t) (β w)) :=
    hβc.surjOn_Icc (left_mem_Icc.2 htw) (right_mem_Icc.2 htw)
  set φ : ℝ → ℝ := fun m => Function.invFunOn β (Icc t w) (α m) with hφ
  have key : ∀ m ∈ Icc s u, φ m ∈ Icc t w ∧ β (φ m) = α m := fun m hm => by
    have h : α m ∈ Icc (β t) (β w) := by
      rw [← h0, ← h1]
      exact ⟨hα.monotoneOn (left_mem_Icc.2 hsu) hm hm.1, hα.monotoneOn hm (right_mem_Icc.2 hsu) hm.2⟩
    exact ⟨Function.invFunOn_mem (hβs h), Function.invFunOn_eq (hβs h)⟩
  have hmono : StrictMonoOn φ (Icc s u) := fun x hx y hy hxy => by
    refine (hβ.lt_iff_lt (key x hx).1 (key y hy).1).1 ?_
    rw [(key x hx).2, (key y hy).2]
    exact hα hx hy hxy
  have hmaps : MapsTo φ (Icc s u) (Icc t w) := fun m hm => (key m hm).1
  have hsur : SurjOn φ (Icc s u) (Icc t w) := fun n hn => by
    have h : β n ∈ Icc (α s) (α u) := by
      rw [h0, h1]
      exact ⟨hβ.monotoneOn (left_mem_Icc.2 htw) hn hn.1, hβ.monotoneOn hn (right_mem_Icc.2 htw) hn.2⟩
    obtain ⟨m, hm, hmn⟩ := hαs h
    exact ⟨m, hm, hβ.injOn (key m hm).1 hn ((key m hm).2.trans hmn)⟩
  have hcont : ContinuousOn φ (Icc s u) := by
    refine continuousOn_iff_continuous_restrict.2 ?_
    have hm : Monotone (hmaps.restrict φ _ _) := fun x y hxy => hmono.monotoneOn x.2 y.2 hxy
    have hs : Function.Surjective (hmaps.restrict φ _ _) := fun n => by
      obtain ⟨m, hm, hmn⟩ := hsur n.2
      exact ⟨⟨m, hm⟩, Subtype.ext hmn⟩
    exact continuous_subtype_val.comp (hm.continuous_of_surjective hs)
  refine ⟨φ, hmono, hcont, ?_, ?_, hsur, fun m hm => ?_⟩
  · have h := key s (left_mem_Icc.2 hsu)
    exact hβ.injOn h.1 (left_mem_Icc.2 htw) (h.2.trans h0)
  · have h := key u (right_mem_Icc.2 hsu)
    exact hβ.injOn h.1 (right_mem_Icc.2 htw) (h.2.trans h1)
  · rw [ha m hm, hb _ (key m hm).1, (key m hm).2]

/-- Two correspondences meeting at one time give one. -/
theorem corr_glue {a b : Passage} {s c u t d w : ℝ} {φ ψ : ℝ → ℝ} (h1 : Corr a b s c t d φ)
    (h2 : Corr a b c u d w ψ) (hsc : s ≤ c) (hcu : c ≤ u) :
    Corr a b s u t w (fun m => if m ≤ c then φ m else ψ m) := by
  set χ : ℝ → ℝ := fun m => if m ≤ c then φ m else ψ m with hχ
  have e1 : EqOn χ φ (Icc s c) := fun m hm => if_pos hm.2
  have e2 : EqOn χ ψ (Icc c u) := fun m hm => by
    rcases eq_or_lt_of_le hm.1 with rfl | h
    · show (if c ≤ c then φ c else ψ c) = ψ c
      rw [if_pos le_rfl, h1.right, h2.left]
    · exact if_neg (not_le.2 h)
  have hU : Icc s c ∪ Icc c u = Icc s u := Icc_union_Icc_eq_Icc hsc hcu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hU]
    exact (h1.mono.congr e1.symm).union (h2.mono.congr e2.symm) (isGreatest_Icc hsc)
      (isLeast_Icc hcu)
  · rw [← hU]
    exact (h1.cont.congr e1).union_of_isClosed (h2.cont.congr e2) isClosed_Icc isClosed_Icc
  · rw [e1 (left_mem_Icc.2 hsc), h1.left]
  · rw [e2 (right_mem_Icc.2 hcu), h2.right]
  · rw [← hU]
    exact ((h1.onto.congr e1.symm).union_union (h2.onto.congr e2.symm)).mono subset_rfl
      Icc_subset_Icc_union_Icc
  · intro m hm
    rcases le_total m c with h | h
    · rw [e1 ⟨hm.1, h⟩]
      exact h1.pos m ⟨hm.1, h⟩
    · rw [e2 ⟨h, hm.2⟩]
      exact h2.pos m ⟨h, hm.2⟩

/-! ### Pieces -/

theorem piece_start_pos {a : Passage} {s u : ℝ} (hsu : s ≤ u) (hc : ContinuousOn a.pos (Icc s u)) :
    (a.piece s u).start = pt (a.pos s) := by
  have h : ContinuousOn (fun x => pt (a.pos (s + (u - s) * x))) unitInterval := by
    refine OnePoint.continuous_coe.comp_continuousOn (hc.comp (by fun_prop) fun x hx => ?_)
    exact ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
  unfold Passage.piece
  rw [IGBlueprint.Lib.N4_3Rep.start_ofFun h]
  simp

/-- A piece does not see the constant stretch before time `0`. -/
theorem piece_clamp {a : Passage} (h0 : ∀ m, a.pos (max m 0) = a.pos m) {s u : ℝ} (hsu : s < u)
    (hu : 0 < u) (hc : ContinuousOn a.pos (Icc (max s 0) u)) :
    a.piece s u = a.piece (max s 0) u := by
  set s' := max s 0 with hs'
  have hs'u : s' < u := max_lt hsu hu
  have hpos : (0:ℝ) < u - s' := sub_pos.2 hs'u
  set F : ℝ → Sph := fun x => pt (a.pos (s' + (u - s') * x)) with hF
  set φ : ℝ → ℝ := fun x => (max (s + (u - s) * x) 0 - s') / (u - s') with hφ
  have e : (fun x => pt (a.pos (s + (u - s) * x))) = F ∘ φ := by
    funext x
    have : s' + (u - s') * φ x = max (s + (u - s) * x) 0 := by
      simp only [hφ]
      rw [mul_div_cancel₀ _ hpos.ne']
      ring
    simp only [hF, Function.comp, this, h0]
  have hFc : ContinuousOn F unitInterval := by
    refine OnePoint.continuous_coe.comp_continuousOn (hc.comp (by fun_prop) fun x hx => ?_)
    exact ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
  have hmem : ∀ x ∈ unitInterval, φ x ∈ unitInterval := fun x hx => by
    have h1 : s + (u - s) * x ≤ u := by nlinarith [hx.1, hx.2]
    have h2 : s' ≤ max (s + (u - s) * x) 0 := by
      refine max_le_max ?_ le_rfl
      nlinarith [hx.1, hx.2]
    refine ⟨div_nonneg (sub_nonneg.2 h2) hpos.le, (div_le_one hpos).2 ?_⟩
    have := max_le h1 hu.le
    linarith
  have hm : MonotoneOn φ unitInterval := fun x _ y _ hxy => by
    have : s + (u - s) * x ≤ s + (u - s) * y := by nlinarith
    exact div_le_div_of_nonneg_right (sub_le_sub_right (max_le_max this le_rfl) _) hpos.le
  have hz : φ 0 = 0 := by
    simp only [hφ, mul_zero, add_zero]
    rw [← hs', sub_self, zero_div]
  have ho : φ 1 = 1 := by
    have : s + (u - s) * 1 = u := by ring
    simp only [hφ, this, max_eq_left hu.le]
    exact div_self hpos.ne'
  show Curve.ofFun (fun x => pt (a.pos (s + (u - s) * x))) = Curve.ofFun F
  rw [e]
  exact IGBlueprint.Lib.StrongMarkov.ofFun_comp' hFc hmem (by fun_prop) hm hz ho

theorem boundaryPassage_max (k θ : ℝ) (c : Curve) (m : ℝ) :
    (boundaryPassage k θ c).pos (max m 0) = (boundaryPassage k θ c).pos m := by
  have h : c.run (max m 0) = c.run m := by
    rcases le_total 0 m with hm | hm
    · rw [max_eq_left hm]
    · rw [max_eq_right hm]
      rcases eq_or_lt_of_le hm with rfl | hm'
      · rfl
      have h0 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
      have hm0 : m ∉ unitInterval := fun h => absurd h.1 (not_le.2 hm')
      unfold Curve.run
      rw [dif_pos h0, dif_neg hm0, if_pos hm']
      rfl
  show value (c.run (max m 0)) = value (c.run m)
  rw [h]

/-! ### Boundary lines -/

theorem rides_flow {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ}
    (hk : flowing k) {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) {x θ : ℝ}
    (hw : (b.word k x θ).ready) {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, (∃ τ, Rides (boundaryPassage k θ (completedTrace (η ω) (ζ ω))) (η ω) (ζ ω) τ) ∧
      η ω 0 = x := by
  filter_upwards [IGBlueprint.Lib.N5_2.ae_continuousOn hF,
    IGBlueprint.Lib.N5_2.ae_transient hk.1 hw.1 hF,
    IGBlueprint.Lib.N5_2Fin.ae_line hk hb hh hF (A := fun ω => completedTrace (η ω) (ζ ω))
      (Eventually.of_forall fun _ => rfl) hw] with ω h2 h3 h4
  obtain ⟨X, hg, hs, -, hl, hlζ, hη, -⟩ := h4
  have hX : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → η ω t = X.η t + x := fun t ht => by rw [hη t ht]; ring
  have hx0 : η ω 0 = x := by
    rw [hX 0 (by simp)]
    obtain ⟨⟨h0, -, -⟩, -⟩ := hg
    have : X.η 0 = 0 := by simpa using h0
    rw [this, zero_add]
  have him : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → 0 ≤ (η ω t).im := fun t ht => by
    rw [hX t ht]
    have := hg.2.1 t (ht.trans_eq hlζ.symm)
    simpa using this
  refine ⟨?_, hx0⟩
  refine IGBlueprint.Lib.N27_4Fin.rides_ct ⟨h2, h3⟩ ?_ (hlζ ▸ hl) (by rw [hx0]; simp)
    (fun t ht => him t ht.le) k θ
  intro s hs' t ht hst
  have hs'' : (s : ℝ≥0∞) < ζ ω := hs'
  have ht'' : (t : ℝ≥0∞) < ζ ω := ht
  rw [hX s hs''.le, hX t ht''.le] at hst
  exact hs.1 (show (s : ℝ≥0∞) < X.life by rw [hlζ]; exact hs'')
    (show (t : ℝ≥0∞) < X.life by rw [hlζ]; exact ht'') (add_right_cancel hst)

/-- After a contact, the line whose end is the end of the common stretch is followed to its end. -/
theorem go_on {A B : Passage} {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ a c : ℝ≥0∞} {τ₁ τ₂ : ℝ → ℝ≥0}
    (R₁ : Rides A η₁ ζ₁ τ₁) (R₂ : Rides B η₂ ζ₂ τ₂) {s t : ℝ} (hs : s ∈ Ico (0:ℝ) 1)
    (ht : t ∈ Ico (0:ℝ) 1) (htc : (τ₂ t : ℝ≥0∞) ≤ c)
    (e : {x : ℝ≥0 // τ₁ s ≤ x ∧ (x : ℝ≥0∞) ≤ a} ≃o {y : ℝ≥0 // τ₂ t ≤ y ∧ (y : ℝ≥0∞) ≤ c})
    (he : ∀ x, η₂ ↑(e x) = η₁ ↑x) (ha : a = ζ₁) (hc : c ≤ ζ₂) {u : ℝ} (hsu : s < u)
    (hu : u < 1) : ∃ v, t < v ∧ v < 1 ∧ A.piece s u = B.piece t v := by
  have hm : ∀ m ∈ Icc s u, m ∈ Ico (0:ℝ) 1 := fun m hm => ⟨hs.1.trans hm.1, hm.2.trans_lt hu⟩
  have hu' : u ∈ Ico (0:ℝ) 1 := hm u (right_mem_Icc.2 hsu.le)
  have hle : ∀ m ∈ Icc s u, τ₁ s ≤ τ₁ m ∧ (τ₁ m : ℝ≥0∞) ≤ a := fun m hm' =>
    ⟨R₁.mono.monotoneOn hs (hm m hm') hm'.1, ha ▸ (R₁.lt m (hm m hm')).le⟩
  set α : ℝ → ℝ≥0 := fun m =>
    if h : τ₁ s ≤ τ₁ m ∧ (τ₁ m : ℝ≥0∞) ≤ a then (e ⟨τ₁ m, h⟩).1 else 0 with hα
  have αe : ∀ m (hm' : m ∈ Icc s u), α m = (e ⟨τ₁ m, hle m hm'⟩).1 := fun m hm' =>
    dif_pos (hle m hm')
  have hαm : StrictMonoOn α (Icc s u) := fun x hx y hy hxy => by
    rw [αe x hx, αe y hy]
    exact e.strictMono (Subtype.mk_lt_mk.2 (R₁.mono (hm x hx) (hm y hy) hxy))
  have hs0 : s ∈ Icc s u := left_mem_Icc.2 hsu.le
  have hu0 : u ∈ Icc s u := right_mem_Icc.2 hsu.le
  have hbot : α s = τ₂ t := by
    rw [αe s hs0]
    set y0 : {y : ℝ≥0 // τ₂ t ≤ y ∧ (y : ℝ≥0∞) ≤ c} := ⟨τ₂ t, le_rfl, htc⟩
    refine le_antisymm ?_ (e ⟨τ₁ s, hle s hs0⟩).2.1
    have h1 : (⟨τ₁ s, hle s hs0⟩ : {x : ℝ≥0 // τ₁ s ≤ x ∧ (x : ℝ≥0∞) ≤ a}) ≤ e.symm y0 :=
      (e.symm y0).2.1
    have h2 := e.monotone h1
    rw [e.apply_symm_apply] at h2
    exact h2
  have htop : (α u : ℝ≥0∞) < ζ₂ := by
    have h1 : (τ₁ u : ℝ≥0∞) < a := ha ▸ R₁.lt u hu'
    obtain ⟨x, hx1, hx2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h1
    have hx1' : τ₁ u < x := ENNReal.coe_lt_coe.1 hx1
    set X : {x : ℝ≥0 // τ₁ s ≤ x ∧ (x : ℝ≥0∞) ≤ a} := ⟨x, (hle u hu0).1.trans hx1'.le, hx2.le⟩
    have h2 : e ⟨τ₁ u, hle u hu0⟩ < e X := e.strictMono (Subtype.mk_lt_mk.2 hx1')
    rw [αe u hu0]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 h2) ((e X).2.2.trans hc)
  obtain ⟨v, hv, hvu⟩ := R₂.surj (α u) htop
  have htv : t < v := by
    refine (R₂.mono.lt_iff_lt ht hv).1 ?_
    rw [hvu, ← hbot]
    exact hαm hs0 hu0 hsu
  have hn : ∀ n ∈ Icc t v, n ∈ Ico (0:ℝ) 1 := fun n hn => ⟨ht.1.trans hn.1, hn.2.trans_lt hv.2⟩
  have hαs : SurjOn α (Icc s u) (Icc (α s) (α u)) := fun y hy => by
    have hy1 : τ₂ t ≤ y := hbot ▸ hy.1
    have hy2 : (y : ℝ≥0∞) ≤ c := by
      have := hy.2
      rw [αe u hu0] at this
      exact (ENNReal.coe_le_coe.2 this).trans (e ⟨τ₁ u, hle u hu0⟩).2.2
    set Y : {y : ℝ≥0 // τ₂ t ≤ y ∧ (y : ℝ≥0∞) ≤ c} := ⟨y, hy1, hy2⟩
    have h1 : (e.symm Y).1 ≤ τ₁ u := by
      have h2 : Y ≤ e ⟨τ₁ u, hle u hu0⟩ := Subtype.coe_le_coe.1 (αe u hu0 ▸ hy.2)
      have h3 := e.symm.monotone h2
      rw [e.symm_apply_apply] at h3
      exact h3
    have hIcc : Icc s u ⊆ Ico (0:ℝ) 1 := hm
    obtain ⟨m, hm', hmy⟩ := (R₁.cont.mono hIcc).surjOn_Icc hs0 hu0 ⟨(e.symm Y).2.1, h1⟩
    refine ⟨m, hm', ?_⟩
    rw [αe m hm']
    have : (⟨τ₁ m, hle m hm'⟩ : {x : ℝ≥0 // τ₁ s ≤ x ∧ (x : ℝ≥0∞) ≤ a}) = e.symm Y :=
      Subtype.ext hmy
    rw [this, e.apply_symm_apply]
  have hAB : ∀ m ∈ Icc s u, A.pos m = η₂ (α m) := fun m hm' => by
    rw [R₁.pos m (hm m hm'), αe m hm', he]
  obtain ⟨φ, hφ⟩ := corr_of_clocks (a := A) (b := B) hsu.le htv.le hαm hαs
    (R₂.mono.mono hn) (R₂.cont.mono hn) hbot hvu.symm hAB (fun n hn' => R₂.pos n (hn n hn'))
  have hAc : ContinuousOn A.pos (Icc s u) := R₁.posCont.mono hm
  have hBc : ContinuousOn B.pos (Icc t v) := R₂.posCont.mono hn
  exact ⟨v, htv, hv.2, piece_eq_of_corr hsu htv hφ hAc hBc⟩

/-- Two lines from the real line with one angle. -/
theorem stay_bdry_bdry {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k x y θ : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hx : (b.word k x θ).ready) (hy : (b.word k y θ).ready) {X Y : Ω → Curve}
    (hX : BoundaryLine k b x θ P h X) (hY : BoundaryLine k b y θ P h Y) :
    ∀ᵐ ω ∂P, StayUntilOne (boundaryPassage k θ (X ω)) (boundaryPassage k θ (Y ω)) := by
  obtain ⟨-, η₁, ζ₁, F₁, e1⟩ := hX
  obtain ⟨-, η₂, ζ₂, F₂, e2⟩ := hY
  filter_upwards [e1, e2, rides_flow hk hb hh hx F₁, rides_flow hk hb hh hy F₂,
    IGBlueprint.Lib.N5_2.ae_agree hk hb hh F₁ F₂] with ω e1 e2 r1 r2 hag
  rw [e1, e2]
  obtain ⟨τ₁, R₁⟩ := r1.1
  obtain ⟨τ₂, R₂⟩ := r2.1
  set A := boundaryPassage k θ (completedTrace (η₁ ω) (ζ₁ ω)) with hA
  set B := boundaryPassage k θ (completedTrace (η₂ ω) (ζ₂ ω)) with hB
  intro s t ⟨u₀, hu, v₀, hv, hsu, htv, heq⟩
  have hu' : u₀ ∈ Ioo (0:ℝ) 1 := R₁.I ▸ hu
  have hv' : v₀ ∈ Ioo (0:ℝ) 1 := R₂.I ▸ hv
  set s' := max s 0 with hs'
  set t' := max t 0 with ht'
  have hs'u : s' < u₀ := max_lt hsu hu'.1
  have ht'v : t' < v₀ := max_lt htv hv'.1
  have hs'0 : s' ∈ Ico (0:ℝ) 1 := ⟨le_max_right _ _, hs'u.trans hu'.2⟩
  have ht'0 : t' ∈ Ico (0:ℝ) 1 := ⟨le_max_right _ _, ht'v.trans hv'.2⟩
  have cA : ∀ u, u < 1 → ContinuousOn A.pos (Icc s' u) := fun u hu1 =>
    R₁.posCont.mono fun m hm => ⟨hs'0.1.trans hm.1, hm.2.trans_lt hu1⟩
  have cB : ∀ v, v < 1 → ContinuousOn B.pos (Icc t' v) := fun v hv1 =>
    R₂.posCont.mono fun m hm => ⟨ht'0.1.trans hm.1, hm.2.trans_lt hv1⟩
  have clA : ∀ u, s < u → 0 < u → u < 1 → A.piece s u = A.piece s' u := fun u h1 h2 h3 =>
    piece_clamp (boundaryPassage_max _ _ _) h1 h2 (cA u h3)
  have clB : ∀ v, t < v → 0 < v → v < 1 → B.piece t v = B.piece t' v := fun v h1 h2 h3 =>
    piece_clamp (boundaryPassage_max _ _ _) h1 h2 (cB v h3)
  have hstart : A.pos s' = B.pos t' := by
    rw [clA u₀ hsu hu'.1 hu'.2, clB v₀ htv hv'.1 hv'.2] at heq
    have := congrArg Curve.start heq
    rw [piece_start_pos hs'u.le (cA u₀ hu'.2), piece_start_pos ht'v.le (cB v₀ hv'.2)] at this
    exact OnePoint.coe_injective this
  have hcontact : η₁ ω (τ₁ s') = η₂ ω (τ₂ t') := by
    rw [← R₁.pos s' hs'0, ← R₂.pos t' ht'0]
    exact hstart
  obtain ⟨a, c, h1, h2, h3, h4, h5, e, he⟩ :=
    hag (τ₁ s') (τ₂ t') (R₁.lt s' hs'0).le (R₂.lt t' ht'0).le hcontact
  rcases h5 with ha | hc
  · left
    intro T hT
    have hT' : T ∈ Ioo (0:ℝ) 1 := R₁.I ▸ hT
    set u := max T u₀ with hudef
    have hu1 : u < 1 := max_lt hT'.2 hu'.2
    have hu0 : 0 < u := hu'.1.trans_le (le_max_right _ _)
    have hsu' : s < u := hsu.trans_le (le_max_right _ _)
    have hs'u' : s' < u := hs'u.trans_le (le_max_right _ _)
    obtain ⟨v, hv1, hv2, hp⟩ := go_on R₁ R₂ hs'0 ht'0 h3 e he ha h4 hs'u' hu1
    have htv' : t < v := (le_max_left _ _).trans_lt hv1
    have hv0 : 0 < v := (le_max_right _ _).trans_lt hv1
    refine ⟨u, R₁.I.symm ▸ ⟨hu0, hu1⟩, v, R₂.I.symm ▸ ⟨hv0, hv2⟩, le_max_left _ _, hsu', htv', ?_⟩
    rw [clA u hsu' hu0 hu1, clB v htv' hv0 hv2]
    exact hp
  · right
    intro T hT
    have hT' : T ∈ Ioo (0:ℝ) 1 := R₂.I ▸ hT
    set v := max T v₀ with hvdef
    have hv1 : v < 1 := max_lt hT'.2 hv'.2
    have hv0 : 0 < v := hv'.1.trans_le (le_max_right _ _)
    have htv' : t < v := htv.trans_le (le_max_right _ _)
    have ht'v' : t' < v := ht'v.trans_le (le_max_right _ _)
    have he' : ∀ y, η₁ ω ↑(e.symm y) = η₂ ω ↑y := fun y => by
      rw [← he (e.symm y), e.apply_symm_apply]
    obtain ⟨u, hu1, hu2, hp⟩ := go_on R₂ R₁ ht'0 hs'0 h1 e.symm he' hc h2 ht'v' hv1
    have hsu' : s < u := (le_max_left _ _).trans_lt hu1
    have hu0 : 0 < u := (le_max_right _ _).trans_lt hu1
    refine ⟨u, R₁.I.symm ▸ ⟨hu0, hu2⟩, v, R₂.I.symm ▸ ⟨hv0, hv1⟩, le_max_left _ _, hsu', htv', ?_⟩
    rw [clA u hsu' hu0 hu2, clB v htv' hv0 hv1]
    exact hp.symm

/-! ### A line from inside and a line from the real line -/

/-- A line from inside and a line from the real line, any two angles. -/
theorem stay_inner_bdry {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k x θ φ : ℝ} {z : ℂ} (hk : flowing k) {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law) {γ : Ω → Ray}
    (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (hw : (b.word k x φ).ready) {X : Ω → Curve} (hX : BoundaryLine k b x φ P h X) :
    ∀ᵐ ω ∂P, StayUntilOne (Passage.ray hWin z (γ ω) k θ) (boundaryPassage k φ (X ω)) := by
  have hprob : IsProbabilityMeasure b.law := IGBlueprint.Lib.P4K4.isProb_law hlaw
  have hdense : H ⊆ closure (H \ {z}) := by
    have hopen : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
    refine ((dense_compl_singleton z).open_subset_closure_inter hopen).trans (closure_mono ?_)
    exact fun w hw => ⟨hw.1, hw.2⟩
  obtain ⟨d, hd, hdz⟩ := IGBlueprint.Lib.N43_2Fin.exists_list (G := H \ {z}) sdiff_subset hdense
  have hne : ∀ i, d i ≠ z := fun i => (hdz i).2
  have pull : ∀ p : HField → Prop, (∀ᵐ g ∂b.law, p g) → ∀ᵐ ω ∂P, p (h ω) := fun p hp =>
    ae_of_ae_map hlaw.1 (by rw [hlaw.2]; exact hp)
  have h1 := pull _ (coverShared_holds k x φ b d hk hb hw hd)
  have h2 := pull _ (IGBlueprint.Lib.P4K4.ae_line_sample hk hb hw)
  have hγ' : ∀ i, RaySample (Background.proper hWin b.mean) (.flow k 0 0) P (d i) φ h
      (fun ω => halfRay k φ b (d i) (h ω)) := fun i =>
    IGBlueprint.Lib.P4K4.half_sample hk hb hlaw (hd.1 (mem_range_self i))
  have fine : ∀ (w : ℂ) (ψ : ℝ) (g : Ω → Ray),
      RaySample (Background.proper hWin b.mean) (.flow k 0 0) P w ψ h g →
      ∀ᵐ ω ∂P, IGBlueprint.Lib.N28_2Fin.Fine (around hWin w) (g ω) := fun w ψ g hg =>
    IGBlueprint.Lib.N28_2Fin.ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of
      IGBlueprint.Lib.N23_1Fin.n23_1 (IGBlueprint.Lib.N28_4Fin.good hk) hk.2
      (b := Background.proper hWin b.mean) (p := .flow k 0 0) (IGBlueprint.Lib.N43_1Fin.half_fits hb) hg
  have hlaw' : HasLawOn P h (Background.proper hWin b.mean).law := by
    have e : (Background.proper hWin b.mean).law = b.law :=
      if_neg IGBlueprint.Lib.N25_6Fin.hWin_ne_top
    rw [e]; exact hlaw
  have h3 := ae_all_iff.2 fun i => fine (d i) φ _ (hγ' i)
  have h4 := fine z θ γ hγ
  have h5 : ∀ᵐ ω ∂P, ∀ i, StayTogether
      (Passage.ray hWin (d i) (halfRay k φ b (d i) (h ω)) k φ)
      (Passage.ray hWin z (γ ω) k θ) := by
    refine ae_all_iff.2 fun i => ?_
    have := merged_stay_window (Background.proper hWin b.mean)
      IGBlueprint.Lib.N25_6Fin.hWin_ne_top k P ![d i, z] ![φ, θ] h
      (fun ω => ![halfRay k φ b (d i) (h ω), γ ω])
      ⟨hk, IGBlueprint.Lib.N43_1Fin.half_fits hb, ‹IsProbabilityMeasure P›, hlaw',
        fun j => by fin_cases j; exacts [hγ' i, hγ]⟩ (hne i)
    exact this
  obtain ⟨-, η, ζ, hF, hXc⟩ := hX
  have h6 := rides_flow (P := P) hk hb hh hw hF
  filter_upwards [hXc, h6, h1, h2, h3, h4, h5,
    IGBlueprint.Lib.N62_6Fin.line_eq_of hk.1 (d := b) hF] with ω eX rf cover ride cfine afine stay eL
  set A := Passage.ray hWin z (γ ω) k θ with hA
  set B := boundaryPassage k φ (X ω) with hB
  obtain ⟨⟨τ0, R0⟩, hη0⟩ := rf
  rw [← eX, ← hB] at R0
  obtain ⟨τ, R⟩ := ride
  have hBL : boundaryPassage k φ (b.line k x φ (h ω)) = B := by rw [hB, eX, eL]
  rw [hBL] at R
  set a := sampleStage (k, b.word k x φ, startField k x φ (h ω)) with ha
  set Γ : ℝ≥0 → ℂ := fun y => a.η y + x with hΓ
  have pA : IsPath A := afine.isPath
  have hlow : ∀ m ∈ A.I, Iic m ⊆ A.I := fun m hm => IGBlueprint.Lib.N28_2Fin.low_alive hm
  have hH : ∀ m ∈ A.I, A.pos m ∈ H := by
    intro m (hm : m ∈ IGBlueprint.Lib.N25_6Fin.Alive (around hWin z) (γ ω))
    have q1 := afine.walks.exp_logPath hm (afine.ne_zero hm)
    have q2 := IGBlueprint.Lib.N25_6Fin.mem_around_hWin.1 (afine.walks.pos_mem hm)
    have q3 : A.pos m = Complex.exp (Ray.logPath (around hWin z) (γ ω) m) + z := by
      show Complex.exp (deck 0 (Ray.logPath (around hWin z) (γ ω) m)) + z = _
      simp [deck]
    rw [q3, q1]
    exact q2
  have injB : InjOn B.pos (Ico 0 1) := R.posInj
  have hxH : (x : ℂ) ∉ H := fun hc => by
    have : (0:ℝ) < (x : ℂ).im := hc
    simp at this
  have hB0 : B.pos 0 = x := by
    rw [R0.pos 0 ⟨le_rfl, one_pos⟩, R0.zero, hη0]
  intro s t ⟨u, hu, v, hv, hsu, htv, heq⟩
  have hv' : v ∈ Ioo (0:ℝ) 1 := R.I ▸ hv
  have hsI : s ∈ A.I := hlow u hu hsu.le
  have cA : ∀ p ∈ A.I, ∀ q ∈ A.I, ContinuousOn A.pos (Icc p q) := fun p hp q hq => pA.contIcc hp hq
  have mA : ∀ p ∈ A.I, ∀ q ∈ A.I, ∀ x x' : ℝ, p ≤ x → x < x' → x' ≤ q →
      ∃ m ∈ Icc x x', A.pos m ≠ A.pos x := fun p hp q hq =>
    IGBlueprint.Lib.N28_4Fin.path_moves pA hp hq
  have cB : ∀ p q : ℝ, 0 ≤ p → q < 1 → ContinuousOn B.pos (Icc p q) := fun p q hp hq =>
    R.posCont.mono fun m hm => ⟨hp.trans hm.1, hm.2.trans_lt hq⟩
  have mB : ∀ p q : ℝ, 0 ≤ p → q < 1 → ∀ x x' : ℝ, p ≤ x → x < x' → x' ≤ q →
      ∃ m ∈ Icc x x', B.pos m ≠ B.pos x := fun p q hp hq x x' h1 h2 h3 =>
    ⟨x', ⟨h2.le, le_rfl⟩, fun he => h2.ne' (injB ⟨hp.trans (h1.trans h2.le), h3.trans_lt hq⟩
      ⟨hp.trans h1, (h2.le.trans h3).trans_lt hq⟩ he)⟩
  have ht0 : 0 < t := by
    by_contra hc
    have hc' : t ≤ 0 := not_lt.1 hc
    have e0 : max t 0 = 0 := max_eq_right hc'
    have cl := piece_clamp (a := B) (by rw [hB]; exact boundaryPassage_max _ _ _) htv hv'.1
      (by rw [e0]; exact cB 0 v le_rfl hv'.2)
    rw [cl, e0] at heq
    have := congrArg Curve.start heq
    rw [piece_start_pos hsu.le (cA s hsI u hu), piece_start_pos hv'.1.le (cB 0 v le_rfl hv'.2),
      hB0] at this
    exact hxH (OnePoint.coe_injective this ▸ hH s hsI)
  obtain ⟨ψ, hψ⟩ := IGBlueprint.Lib.N28_4Fin.corr_of_piece_moves htv hsu (cB t v ht0.le hv'.2)
    (mB t v ht0.le hv'.2) (cA s hsI u hu) (mA s hsI u hu) heq.symm
  have ψI : ∀ m ∈ Icc t v, ψ m ∈ A.I := fun m hm => pA.ord.out hsI hu (hψ.maps htv.le hm)
  have F : ∀ n, v ≤ n → n < 1 → (∀ m ∈ Icc t n, B.pos m ∈ H) →
      ∃ w ∈ A.I, ∃ χ, Corr B A t n s w χ := by
    intro n hvn hn1 hnH
    rcases eq_or_lt_of_le hvn with rfl | hvn'
    · exact ⟨u, hu, ψ, hψ⟩
    set t' := (t + v) / 2 with ht'
    have htt' : t < t' := by rw [ht']; linarith
    have ht'v : t' < v := by rw [ht']; linarith
    have hI : ∀ m, t ≤ m → m ≤ n → m ∈ Ico (0:ℝ) 1 := fun m h1 h2 =>
      ⟨ht0.le.trans h1, h2.trans_lt hn1⟩
    have htn : t ≤ n := htv.le.trans hvn
    have htI := hI t le_rfl htn
    have ht'I := hI t' htt'.le (ht'v.le.trans hvn)
    have hnI := hI n htn le_rfl
    have hr1 : τ t < τ t' := R.mono htI ht'I htt'
    have hr2 : τ t' < τ n := R.mono ht'I hnI (ht'v.trans_le hvn)
    have hsub : a.η '' Icc (τ t) (τ n) ⊆ H := by
      rintro _ ⟨y, hy, rfl⟩
      have hIcc : Icc t n ⊆ Ico (0:ℝ) 1 := fun m hm => hI m hm.1 hm.2
      obtain ⟨m, hm, hmy⟩ := (R.cont.mono hIcc).surjOn_Icc (left_mem_Icc.2 htn)
        (right_mem_Icc.2 htn) hy
      have hmH := hnH m hm
      rw [R.pos m (hIcc hm), hmy] at hmH
      have : (0:ℝ) < (a.η y + (x:ℂ)).im := hmH
      show (0:ℝ) < (a.η y).im
      simpa using this
    obtain ⟨i, s', hs', clk, t₁, t₂, h12, hIic, -, hcm, hcc, hc1, hc2, hpos⟩ :=
      cover (τ t) (τ t') (τ n) hr1 hr2 (R.lt n hnI) hsub univ univ_mem
    set C := Passage.ray hWin (d i) (halfRay k φ b (d i) (h ω)) k φ with hC
    have pC : IsPath C := (cfine i).isPath
    have ht'Icc : Icc t t' ⊆ Ico (0:ℝ) 1 := fun m hm => hI m hm.1 (hm.2.trans (ht'v.le.trans hvn))
    obtain ⟨b₁, hb₁, hbs⟩ := (R.cont.mono ht'Icc).surjOn_Icc (left_mem_Icc.2 htt'.le)
      (right_mem_Icc.2 htt'.le) ⟨hs'.1.le, hs'.2.le⟩
    have hb₁I := ht'Icc hb₁
    have htb : t < b₁ := (R.mono.lt_iff_lt htI hb₁I).1 (hbs ▸ hs'.1)
    have hbv : b₁ < v := hb₁.2.trans_lt ht'v
    have hbn : b₁ < n := hbv.trans_le hvn
    have hbnI : Icc b₁ n ⊆ Ico (0:ℝ) 1 := fun m hm => hI m (htb.le.trans hm.1) hm.2
    set α : ℝ → ℝ≥0 := fun m => (clk m).toNNReal with hα
    have hα1 : α t₁ = τ b₁ := by simp only [hα, hc1, Real.toNNReal_coe, hbs]
    have hα2 : α t₂ = τ n := by simp only [hα, hc2, Real.toNNReal_coe]
    have hclk0 : ∀ m ∈ Icc t₁ t₂, 0 ≤ clk m := fun m hm => by
      have := hcm.monotoneOn (left_mem_Icc.2 h12.le) hm hm.1
      exact (s'.coe_nonneg.trans_eq hc1.symm).trans this
    have hαm : StrictMonoOn α (Icc t₁ t₂) := fun p hp q hq hpq =>
      (Real.toNNReal_lt_toNNReal_iff_of_nonneg (hclk0 p hp)).2 (hcm hp hq hpq)
    have hαs : SurjOn α (Icc t₁ t₂) (Icc (α t₁) (α t₂)) :=
      (continuous_real_toNNReal.comp_continuousOn hcc).surjOn_Icc (left_mem_Icc.2 h12.le)
        (right_mem_Icc.2 h12.le)
    obtain ⟨χ₁, hχ₁⟩ := corr_of_clocks (a := C) (b := B) (Γ := Γ) h12.le hbn.le hαm hαs
      (R.mono.mono hbnI) (R.cont.mono hbnI) hα1 hα2 (fun m hm => hpos m hm)
      (fun m hm => R.pos m (hbnI hm))
    obtain ⟨tC, htC, htCv⟩ := hχ₁.onto ⟨hbv.le, hvn⟩
    have h1C : t₁ < tC := by
      refine lt_of_le_of_ne htC.1 fun he => ?_
      rw [← he, hχ₁.left] at htCv
      exact hbv.ne htCv
    have cC : ∀ p q : ℝ, p ≤ t₂ → q ∈ C.I → ContinuousOn C.pos (Icc p q) := fun p q hp hq =>
      pC.contIcc (hIic hp) hq
    have mC : ∀ p q : ℝ, p ≤ t₂ → q ∈ C.I → ∀ x x' : ℝ, p ≤ x → x < x' → x' ≤ q →
        ∃ m ∈ Icc x x', C.pos m ≠ C.pos x := fun p q hp hq =>
      IGBlueprint.Lib.N28_4Fin.path_moves pC (hIic hp) hq
    have ψb : Corr B A b₁ v (ψ b₁) u ψ := by
      have q := IGBlueprint.Lib.N28_2.corr_sub hψ htb.le hbv.le le_rfl
      rwa [hψ.right] at q
    have hχ₁v : Corr C B t₁ tC b₁ v χ₁ := by
      have q := hχ₁.restrict h1C.le htC.2
      rwa [htCv] at q
    have CA := IGBlueprint.Lib.N28_2.corr_trans h1C.le hχ₁v ψb
    have hψb : ψ b₁ < u := by
      have q := hψ.mono ⟨htb.le, hbv.le⟩ (right_mem_Icc.2 htv.le) hbv
      rwa [hψ.right] at q
    have hψbI : ψ b₁ ∈ A.I := ψI b₁ ⟨htb.le, hbv.le⟩
    have hout : C.sameOut A t₁ (ψ b₁) :=
      ⟨tC, hIic htC.2, u, hu, h1C, hψb,
        piece_eq_of_corr h1C hψb CA (cC t₁ tC h12.le (hIic htC.2)) (cA _ hψbI u hu)⟩
    obtain ⟨u', hu', w', hw', htu', h1u', hw'b, heq'⟩ :=
      (stay i t₁ (ψ b₁) hout).1 t₂ (hIic (mem_Iic.2 le_rfl))
    obtain ⟨χ₂, hχ₂⟩ := IGBlueprint.Lib.N28_4Fin.corr_of_piece_moves h1u' hw'b (cC t₁ u' h12.le hu')
      (mC t₁ u' h12.le hu') (cA _ hψbI w' hw') (mA _ hψbI w' hw') heq'
    have hχ₂t := hχ₂.restrict h12.le htu'
    obtain ⟨χ₃, hχ₃, -, -⟩ := IGBlueprint.Lib.N28_2.corr_symm h12.le hχ₁
    have BA := IGBlueprint.Lib.N28_2.corr_trans hbn.le hχ₃ hχ₂t
    have ψt := hψ.restrict htb.le hbv.le
    have glued := corr_glue ψt BA htb.le hbn.le
    refine ⟨χ₂ t₂, ?_, _, glued⟩
    have := (hχ₂.maps h1u'.le ⟨h12.le, htu'⟩).2
    exact hlow w' hw' this
  have pieceF : ∀ n w χ, v ≤ n → n < 1 → w ∈ A.I → Corr B A t n s w χ →
      s < w ∧ t < n ∧ A.piece s w = B.piece t n := by
    intro n w χ hvn hn1 hw' hχ
    have htn : t < n := htv.trans_le hvn
    have hsw : s < w := by
      have q := hχ.mono (left_mem_Icc.2 htn.le) (right_mem_Icc.2 htn.le) htn
      rwa [hχ.left, hχ.right] at q
    exact ⟨hsw, htn, (piece_eq_of_corr htn hsw hχ (cB t n ht0.le hn1) (cA s hsI w hw')).symm⟩
  have hfirst : ∀ m ∈ Icc t v, B.pos m ∈ H := fun m hm => by
    rw [hψ.pos m hm]
    exact hH _ (ψI m hm)
  by_cases hall : ∀ m ∈ Ico t 1, B.pos m ∈ H
  · right
    intro T hT
    have hT' : T ∈ Ioo (0:ℝ) 1 := R.I ▸ hT
    set n := max T v with hn
    have hn1 : n < 1 := max_lt hT'.2 hv'.2
    have hvn : v ≤ n := le_max_right _ _
    obtain ⟨w, hw', χ, hχ⟩ := F n hvn hn1 fun m hm => hall m ⟨hm.1, hm.2.trans_lt hn1⟩
    obtain ⟨hsw, htn, hp⟩ := pieceF n w χ hvn hn1 hw' hχ
    exact ⟨w, hw', n, R.I.symm ▸ ⟨ht0.trans htn, hn1⟩, le_max_left _ _, hsw, htn, hp⟩
  · left
    push Not at hall
    obtain ⟨m₀, hm₀, hm₀H⟩ := hall
    have hopen : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
    set S : Set ℝ := Icc t m₀ ∩ B.pos ⁻¹' Hᶜ with hS
    have hScl : IsClosed S :=
      (cB t m₀ ht0.le hm₀.2).preimage_isClosed_of_isClosed isClosed_Icc hopen.isClosed_compl
    have hScp : IsCompact S := isCompact_Icc.of_isClosed_subset hScl inter_subset_left
    obtain ⟨sg, hσS, hσ⟩ := hScp.exists_isLeast ⟨m₀, ⟨hm₀.1, le_rfl⟩, hm₀H⟩
    have hσ1 : sg < 1 := hσS.1.2.trans_lt hm₀.2
    have hvσ : v < sg := by
      by_contra hc
      exact hσS.2 (hfirst sg ⟨hσS.1.1, not_lt.1 hc⟩)
    have hbefore : ∀ m, t ≤ m → m < sg → B.pos m ∈ H := fun m h1 h2 => by
      by_contra hc
      exact absurd (hσ ⟨⟨h1, h2.le.trans hσS.1.2⟩, hc⟩) (not_le.2 h2)
    intro T hT
    by_contra hcon
    have hsub : B.pos '' Ico v sg ⊆ A.pos '' Icc s T := by
      rintro _ ⟨n, hn, rfl⟩
      have hn1 : n < 1 := hn.2.trans hσ1
      obtain ⟨w, hw', χ, hχ⟩ := F n hn.1 hn1 fun m hm => hbefore m hm.1 (hm.2.trans_lt hn.2)
      obtain ⟨hsw, htn, hp⟩ := pieceF n w χ hn.1 hn1 hw' hχ
      have hwT : w < T := by
        by_contra hc
        exact hcon ⟨w, hw', n, R.I.symm ▸ ⟨ht0.trans htn, hn1⟩, not_lt.1 hc, hsw, htn, hp⟩
      refine ⟨w, ⟨hsw.le, hwT.le⟩, ?_⟩
      have q := hχ.pos n (right_mem_Icc.2 htn.le)
      rw [hχ.right] at q
      exact q.symm
    have hcl : IsClosed (A.pos '' Icc s T) :=
      (isCompact_Icc.image_of_continuousOn (cA s hsI T hT)).isClosed
    have hmem : B.pos sg ∈ closure (B.pos '' Ico v sg) := by
      have hc : ContinuousWithinAt B.pos (Ico v sg) sg := by
        have hsubI : Icc v sg ⊆ Icc t sg := Icc_subset_Icc_left htv.le
        refine (((cB t sg ht0.le hσ1).mono hsubI) sg (right_mem_Icc.2 hvσ.le)).mono
          Ico_subset_Icc_self
      refine hc.mem_closure_image ?_
      rw [closure_Ico hvσ.ne]
      exact right_mem_Icc.2 hvσ.le
    obtain ⟨w, hw', hwσ⟩ := closure_minimal hsub hcl hmem
    exact hσS.2 (hwσ ▸ hH w (pA.ord.out hsI hT hw'))

/-! ### The theorems -/

/-- Half plane, at least one start on the real line. Two starts on the line have one angle. -/
def MergedStayHalfPlane : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ), flowing k →
    ∀ (b : Steps), b.valid → ∀ (h : Ω → HField),
    InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
    ∀ (s₁ s₂ : Start) (θ₁ θ₂ : ℝ) (A B : Ω → Passage),
    ¬(s₁.isInner ∧ s₂.isInner) → (¬s₁.isInner → ¬s₂.isInner → θ₁ = θ₂) →
    IsLine k b P h s₁ θ₁ A → IsLine k b P h s₂ θ₂ B →
    ∀ᵐ ω ∂P, StayUntilOne (A ω) (B ω)

theorem merged_stay_halfPlane : MergedStayHalfPlane := by
  intro Ω _ P _ k hk b hb h hh hlaw s₁ s₂ θ₁ θ₂ A B hin hθ hA hB
  cases s₁ with
  | inner z =>
    cases s₂ with
    | inner w => exact absurd ⟨trivial, trivial⟩ hin
    | bdry y =>
      obtain ⟨γ, hγ, rfl⟩ := hA
      obtain ⟨hw, X, hX, rfl⟩ := hB
      exact stay_inner_bdry P hk hb hh hlaw hγ hw hX
  | bdry x =>
    cases s₂ with
    | inner z =>
      obtain ⟨γ, hγ, rfl⟩ := hB
      obtain ⟨hw, X, hX, rfl⟩ := hA
      filter_upwards [stay_inner_bdry P hk hb hh hlaw hγ hw hX] with ω q using q.symm
    | bdry y =>
      have e : θ₁ = θ₂ := hθ (fun c => c) (fun c => c)
      subst e
      obtain ⟨hx, X, hX, rfl⟩ := hA
      obtain ⟨hy, Y, hY, rfl⟩ := hB
      exact stay_bdry_bdry P hk hb hh hx hy hX hY

/-- A simply connected domain other than the half plane, read in a chart. Only the lines of the
pulled-back field in the half-plane. -/
theorem merged_stay_domain (half : MergedStayHalfPlane) (c : Domain.Chart) (hc : c.good) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ) (hk : flowing k)
    (b : Steps) (hb : b.valid) (h : Ω → Fld c.D)
    (hm : Measurable h) (hlaw : HasLawOn P h (gffLaw c.D (c.mean k b)))
    (s₁ s₂ : Start) (θ₁ θ₂ : ℝ) (A B : Ω → Passage)
    (hin : ¬(s₁.isInner ∧ s₂.isInner)) (hθ : ¬s₁.isInner → ¬s₂.isInner → θ₁ = θ₂)
    (hA : IsLine k b P (fun ω => c.pull k (h ω)) s₁ θ₁ A)
    (hB : IsLine k b P (fun ω => c.pull k (h ω)) s₂ θ₂ B) :
    ∀ᵐ ω ∂P, StayUntilOne (A ω) (B ω) := by
  obtain ⟨hlaw', hh⟩ := chart_field c hc k b hb P h hm hlaw
  exact half P k hk b hb _ hh hlaw' s₁ s₂ θ₁ θ₂ A B hin hθ hA hB

end IGBlueprint.PrintedIV
