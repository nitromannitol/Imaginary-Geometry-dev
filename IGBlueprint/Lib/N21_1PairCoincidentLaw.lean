import IGBlueprint.Lib.N21_1PairCanonicalLaw
import IGBlueprint.Lib.OneUnique

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw

/-- Expand a single cut-angle force into an arbitrary finite group
of coincident labelled angles with their own turn indices. -/
def expandCoincident (a : CircleWord) (r : Radial) : Radial :=
  ⟨r.W,fun i t => if h : i < a.data.length then r.V 0 t-a.offset ⟨i,h⟩ else 0,r.life⟩

theorem expandCoincident_gap (a : CircleWord) (r : Radial) (i : a.Idx) :
    (expandCoincident a r).gap a i=r.oneGap := by
  funext t
  simp only [Radial.gap,expandCoincident,dif_pos i.isLt,Radial.oneGap]
  ring

theorem expandCoincident_continuous {a : CircleWord} {r : Radial}
    (h : Continuous r.W ∧ ∀ i, Continuous (r.V i)) :
    Continuous (expandCoincident a r).W ∧ ∀ i, Continuous ((expandCoincident a r).V i) := by
  refine ⟨h.1,fun i => ?_⟩
  by_cases hi : i < a.data.length
  · have he : (expandCoincident a r).V i=fun t => r.V 0 t-a.offset ⟨i,hi⟩ := by
      funext t; simp only [expandCoincident,dif_pos hi]
    rw [he]
    exact (h.2 0).sub continuous_const
  · simpa only [expandCoincident,dif_neg hi] using (continuous_const (y := (0:ℝ)) : Continuous (fun _ : ℝ≥0 => (0:ℝ)))

/-- Splitting a common force into labelled identical cut gaps preserves
the equation with the exact sum of the weights. -/
theorem expandCoincident_solves {q μ x : ℝ} {a : CircleWord} (ha : ∀ i : a.Idx, a.gap i=x)
    (hρ : -2 < a.total) {r : Radial} {B : Angle}
    (hs : r.solves q μ (.one a.w (a.w+x) a.total) B) (hl : r.life=⊤) :
    (expandCoincident a r).solves q μ a B := by
  let R := expandCoincident a r
  have hcont := expandCoincident_continuous (a := a) ⟨hs.1.1,hs.1.2.1⟩
  have hl' : R.life=⊤ := hl
  refine ⟨⟨hcont.1,hcont.2,fun i hi => ?_,fun t ht => ?_⟩,fun t ht => ?_⟩
  · funext s; simp [R,expandCoincident,not_lt.2 hi]
  · rw [hl'] at ht
    exact (ENNReal.coe_ne_top (top_unique ht)).elim
  · let o := CircleWord.one a.w (a.w+x) a.total
    let i₀ : o.Idx := ⟨0,by simp [o,CircleWord.one]⟩
    have hh := hs.2 t (by simp [hl])
    have hg : r.gap o i₀=r.oneGap := by rw [radial_gap_one]; rfl
    have hgap : r.oneGap t ∈ Icc 0 (2*π) := by
      have h := hh.1.2 (cutLabel r o t i₀)
      rw [cutLabel_gap,hg] at h
      exact h
    have hk (y : ℝ) : (R.atCut a t).atGap y=if r.oneGap t=y then a.total else 0 := by
      rw [cut_atGap_sum]
      simp only [R,expandCoincident_gap]
      split_ifs <;> simp [CircleWord.total]
    have hnot : ¬ (R.atCut a t).killed := by
      unfold CircleWord.killed
      rw [hk,hk]
      push_neg
      constructor <;> split_ifs <;> linarith
    refine ⟨(ordered_cut_iff a R t).2 ⟨fun i j _ => ?_,fun i => ?_⟩,
      ?_,fun i => ⟨?_,?_⟩,?_⟩
    · simp only [R,expandCoincident_gap,le_refl]
    · simpa only [R,expandCoincident_gap] using hgap
    · change (R.atCut a t).killed ↔ (t:ℝ≥0∞)=R.life
      rw [hl']
      exact iff_of_false hnot ENNReal.coe_ne_top
    · have h := (hh.2.2.1 i₀).1
      rw [hg] at h
      simpa only [R,expandCoincident_gap] using h
    · have h := (hh.2.2.1 i₀).2
      rw [hg,one_v,one_idx_val _ _ _ i₀] at h
      rw [show (expandCoincident a r).gap a i=r.oneGap from expandCoincident_gap a r i]
      simp only [expandCoincident,dif_pos i.isLt]
      rw [h]
      have hi := ha i
      unfold CircleWord.gap at hi
      linarith
    · have hw := hh.2.2.2
      have hsum : (∑ i : o.Idx, o.ρ i*cotInt (r.gap o i) t)=a.total*cotInt r.oneGap t := by
        have he : ∀ i : o.Idx, o.ρ i*cotInt (r.gap o i) t=a.total*cotInt r.oneGap t := by
          intro i; rw [radial_gap_one,one_ρ]; rfl
        rw [Finset.sum_congr rfl fun i _ => he i,Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_length,one_smul]
      rw [hsum] at hw
      have he : (∑ i : a.Idx, a.ρ i*cotInt (R.gap a i) t)=a.total*cotInt r.oneGap t := by
        simp only [R,expandCoincident_gap,← Finset.sum_mul,CircleWord.total]
      rw [he]
      exact hw

/-- On continuous codes the expansion map is Borel. -/
theorem measurable_expandCoincident_decode (a : CircleWord) :
    Measurable (fun c : RadialCode => expandCoincident a (decodeRadial c)) := by
  apply measurable_comap_iff.2
  have hc (c : RadialCode) : decide (Continuous (expandCoincident a (decodeRadial c)).W ∧
      ∀ i, Continuous ((expandCoincident a (decodeRadial c)).V i))=true :=
    decide_eq_true (expandCoincident_continuous (decodeRadial_continuous c))
  change Measurable (fun c : RadialCode => ((expandCoincident a (decodeRadial c)).W,
    (expandCoincident a (decodeRadial c)).V,(expandCoincident a (decodeRadial c)).life,
    decide (Continuous (expandCoincident a (decodeRadial c)).W ∧ ∀ i, Continuous ((expandCoincident a (decodeRadial c)).V i))))
  simp only [hc]
  refine (measurable_decodeAngle.comp measurable_fst).prodMk
    ((Measurable.of_eval fun i => ?_).prodMk (measurable_snd.snd.prodMk measurable_const))
  apply Measurable.of_eval
  intro t
  by_cases hi : i < a.data.length
  · simp only [expandCoincident,dif_pos hi]
    exact ((measurable_pi_apply t).comp (measurable_decodeAngle.comp
      ((measurable_pi_apply 0).comp measurable_snd.fst))).sub_const (a.offset ⟨i,hi⟩)
  · simp only [expandCoincident,dif_neg hi]
    exact measurable_const

/-- There is an actual radial law for any finite family of coincident
cut gaps with admissible total weight, retaining every original label. -/
theorem exists_radialLaw_coincident {q μ x : ℝ} {a : CircleWord}
    (ha : ∀ i : a.Idx, a.gap i=x) (hρ : -2 < a.total) (hx : x ∈ Icc 0 (2*π)) :
    ∃ ν, RadialLaw q μ a ν := by
  obtain ⟨Ω,mΩ,P,hP,B,hB,hBm,hBc,hB0⟩ := IGBlueprint.Lib.OneUnique.exists_goodBM
  letI : IsProbabilityMeasure P := hP
  let F := radFilt q a.total μ x hBm hBc hρ
  let X := radProc q a.total μ a.w x B
  have hS : RadialSDE q μ (.one a.w (a.w+x) a.total) P F X B :=
    radialSDE_radProc hB hBm hBc hB0 hρ hx
  let Y (ω : Ω) := expandCoincident a (X ω)
  have hY : Measurable Y := by
    have he : Y=(fun c => expandCoincident a (decodeRadial c)) ∘ encodeRadial ∘ X := by
      funext ω
      change expandCoincident a (X ω)=expandCoincident a (decodeRadial (encodeRadial (X ω)))
      rw [decodeRadial_encode (show Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i) from continuous_radProc hBc hρ ω)]
    rw [he]
    exact (measurable_expandCoincident_decode a).comp (measurable_encodeRadial.comp hS.2.1)
  have hYa : Adapted F (fun t ω => (Y ω).past t) := by
    intro t
    have h := hS.2.2.2.1 t
    letI : MeasurableSpace Ω := F t
    refine h.fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk h.snd.snd)
    apply Measurable.of_eval
    intro s
    by_cases hi : i < a.data.length
    · simp only [Y,expandCoincident,Radial.past,dif_pos hi]
      exact ((measurable_pi_apply s).comp ((measurable_pi_apply 0).comp h.snd.fst)).sub_const (a.offset ⟨i,hi⟩)
    · simp only [Y,expandCoincident,Radial.past,dif_neg hi]
      exact measurable_const
  exact ⟨P.map Y,⟨Ω,mΩ,P⟩,F,Y,B,⟨hP,hY,hS.2.2.1,hYa,hS.2.2.2.2.mono fun ω hω =>
    expandCoincident_solves ha hρ hω (radProc_life ω)⟩,hY.aemeasurable,rfl⟩

end IGBlueprint.Lib.N21_1Pair
