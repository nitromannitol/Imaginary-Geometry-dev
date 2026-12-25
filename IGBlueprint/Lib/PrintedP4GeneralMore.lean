import IGBlueprint.Lib.PrintedP4GeneralLine
import IGBlueprint.Lib.PrintedP4GeneralExist
import IGBlueprint.Lib.N21_2FieldSequence

/-!
# Lines seen up to the exit: monotonicity in the set and a linear change of time
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.General

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_4Fin
  IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.P4K4 InteractingSLE

/-- Lines seen up to the exit from a smaller and from a larger set are stops of one path. -/
theorem lineUpTo_mono {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (g : ℝ → ℝ) (S : Set ℝ) (u : ℂ → ℝ) (b b' : Steps) (V V' : Set ℂ)
    (hd : NearData g S u b V) (hd' : NearData g S u b' V') (hVV : V ⊆ V')
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h g S)
    (hlaw : HasLawOn P h (gffLaw hWin u)) (x θ : ℝ) (hx : (x : ℂ) ∈ V) (hr : (b.word k x θ).ready)
    (X X' : Ω → Curve) (hX : LineUpTo k b x θ V hd.open_ P h X)
    (hX' : LineUpTo k b' x θ V' hd'.open_ P h X') :
    ∀ᵐ ω ∂P, ∃ (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞), X ω = upTo V η ζ ∧ X' ω = upTo V' η ζ := by
  have hX'0 := hX'
  obtain ⟨-, F', η', ζ', hF', hfl', hup', hP'⟩ := hX'0
  have hb' : b'.valid := hd'.valid
  have : IsProbabilityMeasure b'.law := N42_1Fin.prob_law hk hb'
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (win V' hd'.open_)) := LQGMetric.standardBorelSpace_distOn _
  have hd'' : NearData g S u b' V := by
    obtain ⟨N, hN, hNV, hgb⟩ := hd'.near
    exact { valid := hd'.valid, countable := hd'.countable, closed := hd'.closed,
            bounded := hd'.bounded, cont := hd'.cont, mean := hd'.mean, open_ := hd.open_,
            isBounded := hd.isBounded, near := ⟨N, hN, fun y hy => hNV y (closure_mono hVV hy), hgb⟩ }
  -- the line of `b'` in the small set
  obtain ⟨F, hF, hFe⟩ := upTo_reader hk hb' x θ hd.open_ hd.isBounded hfl'
  have hrm : Measurable (restrictField (U := hWin) (win V hd.open_)) :=
    N2_3R.measurable_restrictField inf_le_right
  have hrm' : Measurable (restrictField (U := hWin) (win V' hd'.open_)) :=
    N2_3R.measurable_restrictField inf_le_right
  have hX'' : LineUpTo k b' x θ V hd.open_ P h (fun ω => F (restrictField (win V hd.open_) (h ω))) :=
    ⟨(hF.comp hrm).comp_aemeasurable hlaw.1, F, η', ζ', hF, hfl', hFe, ae_of_all _ fun _ => rfl⟩
  have hXX := (lineUpTo_exists_unique P k hk g S u b V hd h hh hlaw x θ hx hr).2 b' hd'' X _ hX hX''
  have hle : win V hd.open_ ≤ win V' hd'.open_ := inf_le_inf_right _ (show V ≤ V' from hVV)
  have hcomp : ∀ y : HField,
      restrictField (win V hd.open_) (restrictField (win V' hd'.open_) y)
        = restrictField (win V hd.open_) y :=
    fun y => IGBlueprint.Lib.N21_2.restrictField_trans hle inf_le_right y
  let p : Fld (win V' hd'.open_) → Prop := fun z =>
    ∃ (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞),
      F (restrictField (win V hd.open_) z) = upTo V η ζ ∧ F' z = upTo V' η ζ
  have key : ∀ᵐ y ∂b'.law, p (restrictField (win V' hd'.open_) y) := by
    filter_upwards [hFe, hup'] with y h1 h2
    refine ⟨η' y, ζ' y, ?_, h2.symm⟩
    rw [hcomp]
    exact h1.symm
  have key' : ∀ᵐ z ∂(gffLaw hWin u).map (restrictField (win V' hd'.open_)), p z :=
    (local_data_ac g S u b' V' hd').1.ae_le (ae_map_of_ae_comp b'.law (p := p) hrm' key)
  have : IsProbabilityMeasure (gffLaw hWin u) := by
    rw [← hlaw.2]
    exact (Measure.isProbabilityMeasure_map_iff hlaw.1).2 inferInstance
  have key'' : ∀ᵐ ω ∂P, p (restrictField (win V' hd'.open_) (h ω)) :=
    ae_of_ae_map hlaw.1 (by rw [hlaw.2]; exact ae_of_ae_map hrm'.aemeasurable key')
  filter_upwards [key'', hXX, hP'] with ω h1 e1 e2
  obtain ⟨η, ζ, h3, h4⟩ := h1
  rw [hcomp] at h3
  exact ⟨η, ζ, e1.trans h3, e2.trans h4⟩

/-- `a` is the initial part of `a'`, in its own time: the two times differ by the factor `c`. -/
structure InitialPart (a a' : Passage) (c : ℝ) : Prop where
  pos_c : 0 < c
  le_one : c ≤ 1
  dom : a.I = Ioo 0 1
  dom' : a'.I = Ioo 0 1
  pos : ∀ t ∈ Ioo (0 : ℝ) 1, a.pos t = a'.pos (c * t)
  arg : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, a.arg s t = a'.arg (c * s) (c * t)
  offset : a.offset = a'.offset

/-- An initial part in this sense is one in the sense of `Sub`. -/
theorem sub_of_initialPart {a a' : Passage} {c : ℝ} (h : InitialPart a a' c)
    (harc : ∀ s ∈ a'.I, a'.localArc s) : Sub a a' (fun t => c * t) := by
  have hc := h.pos_c
  have hmaps : ∀ t ∈ Ioo (0 : ℝ) 1, c * t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨mul_pos hc ht.1, lt_of_le_of_lt (mul_le_of_le_one_left ht.1.le h.le_one) ht.2⟩
  have hpath' : IsPath a' := ⟨h.dom' ▸ ordConnected_Ioo, harc⟩
  have hpath : IsPath a := by
    refine ⟨h.dom ▸ ordConnected_Ioo, fun s hs => ?_⟩
    rw [h.dom] at hs
    obtain ⟨d', hd', -, hcont, hinj, hsec⟩ := harc (c * s) (h.dom' ▸ hmaps s hs)
    set d : ℝ := min (d' / c) (min s (1 - s) / 2) with hd
    have hd0 : 0 < d := by
      have := lt_min hs.1 (sub_pos.2 hs.2)
      exact lt_min (div_pos hd' hc) (by positivity)
    have hcd : c * d ≤ d' := by
      have h1 : d ≤ d' / c := min_le_left _ _
      rw [le_div_iff₀ hc] at h1
      rwa [mul_comm] at h1
    have h2 : d ≤ min s (1 - s) / 2 := min_le_right _ _
    have h3 := min_le_left s (1 - s)
    have h4 := min_le_right s (1 - s)
    have hsub : Icc (s - d) (s + d) ⊆ Ioo (0 : ℝ) 1 := fun x hx =>
      ⟨by linarith [hx.1, hs.1], by linarith [hx.2, hs.2]⟩
    have hmt : MapsTo (fun x => c * x) (Icc (s - d) (s + d)) (Icc (c * s - d') (c * s + d')) := by
      intro x hx
      have e1 := mul_le_mul_of_nonneg_left hx.1 hc.le
      have e2 := mul_le_mul_of_nonneg_left hx.2 hc.le
      rw [mul_sub] at e1
      rw [mul_add] at e2
      exact ⟨by linarith, by linarith⟩
    have hpe : ∀ x ∈ Icc (s - d) (s + d), a.pos x = a'.pos (c * x) := fun x hx => h.pos x (hsub hx)
    have hmsec : MapsTo (fun q : ℝ × ℝ => (c * q.1, c * q.2))
        (secantDomain (Icc (s - d) (s + d))) (secantDomain (Icc (c * s - d') (c * s + d'))) :=
      fun q hq => ⟨hmt hq.1, hmt hq.2.1, mul_lt_mul_of_pos_left hq.2.2 hc⟩
    refine ⟨d, hd0, h.dom ▸ hsub, (hcont.comp (continuous_const_mul c).continuousOn hmt).congr hpe,
      fun x hx y hy e => ?_, ?_, fun q hq => ?_⟩
    · rw [hpe x hx, hpe y hy] at e
      exact mul_left_cancel₀ hc.ne' (hinj (hmt hx) (hmt hy) e)
    · refine (hsec.1.comp (Continuous.continuousOn (by fun_prop :
        Continuous fun q : ℝ × ℝ => (c * q.1, c * q.2))) hmsec).congr fun q hq => ?_
      exact h.arg q.1 (hsub hq.1) q.2 (hsub hq.2.1)
    · rw [hpe _ hq.1, hpe _ hq.2.1, h.arg q.1 (hsub hq.1) q.2 (hsub hq.2.1)]
      exact hsec.2 _ (hmsec hq)
  refine ⟨h.dom, h.dom', hmaps, fun s _ t _ hst => mul_lt_mul_of_pos_left hst hc,
    fun s _ => (continuous_const_mul c).continuousAt, fun s hs v hv hle => ?_,
    fun s hs => (h.pos s hs).symm, fun r hr w hw _ => h.arg r hr w hw, h.offset, hpath, hpath'⟩
  have hle' : v / c ≤ s := (div_le_iff₀ hc).2 (by rw [mul_comm]; exact hle)
  exact ⟨v / c, ⟨div_pos hv.1 hc, lt_of_le_of_lt hle' hs.2⟩, mul_div_cancel₀ v hc.ne'⟩

/-- Freshness goes back from the longer passage to its initial part. -/
theorem fresh_of_sub {a a' : Passage} {c s : ℝ} (hc : 0 < c) (h : Sub a a' (fun t => c * t))
    (hs : s ∈ a.I) (hf : a'.fresh (c * s)) : a.fresh s := by
  obtain ⟨-, -, hN⟩ := hf
  refine ⟨h.path.arc s hs, ⟨hs, self_mem_Iic⟩, fun N hN' hcl => ?_⟩
  have hpre : (fun y => y / c) ⁻¹' N ∈ 𝓝 (c * s) := by
    refine (continuous_id.div_const c).continuousAt.preimage_mem_nhds ?_
    show N ∈ 𝓝 (c * s / c)
    rwa [mul_div_cancel_left₀ s hc.ne']
  refine hN _ hpre ?_
  rw [h.posI hs]
  refine closure_mono ?_ hcl
  rintro z ⟨v, ⟨hvJ, hvN⟩, rfl⟩
  refine ⟨c * v, ⟨h.image_Iic hs ▸ mem_image_of_mem (fun t => c * t) hvJ, fun hm => hvN ?_⟩,
    h.posI hvJ.1⟩
  have hm' : c * v / c ∈ N := hm
  rwa [mul_div_cancel_left₀ v hc.ne'] at hm'

/-- **A linear change of time.**  The contacts and the rules for initial parts are those of the whole lines. -/
theorem rules_initialPart (k : ℝ) (a a' b b' : Passage) (c d : ℝ) (ha : InitialPart a a' c)
    (hb : InitialPart b b' d) (harc : ∀ s ∈ a'.I, a'.localArc s) (hbrc : ∀ t ∈ b'.I, b'.localArc t) :
    (∀ T s t, a.firstAt b T s t → a'.firstAt b' (c * T) (c * s) (d * t)) ∧
    (∀ s ∈ a.I, ∀ t ∈ b.I, (a.freshAt b s t ↔ a'.freshAt b' (c * s) (d * t))) ∧
    (∀ s ∈ a.I, ∀ t ∈ b.I, a'.rule b' k (c * s) (d * t) → a.rule b k s t) ∧
    (∀ s ∈ a.I, ∀ t ∈ b.I, Meets k a' b' (c * s) (d * t) → Meets k a b s t) := by
  have hA := sub_of_initialPart ha harc
  have hB := sub_of_initialPart hb hbrc
  have hchi : chi 2 ≠ 0 :=
    (IGBlueprint.Lib.N43_1Fin.chi_pos (show flowing 2 by constructor <;> norm_num)).ne'
  refine ⟨fun T s t h => hA.firstAt hB h, fun s hs t ht => ⟨fun h => hA.freshAt hB h, fun h => ?_⟩,
    fun s hs t ht r => ?_, fun s hs t ht r => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨fresh_of_sub ha.pos_c hA hs h1, fresh_of_sub hb.pos_c hB ht h2, ?_⟩
    rw [← hA.posI hs, ← hB.posI ht]
    exact h3
  · exact rule_tr (hA.twin hchi hs).symm (hB.twin hchi ht).symm r
  · exact RuleAt.tr (hA.twin hchi hs) (hB.twin hchi ht) r

end IGBlueprint.PrintedIV.General
