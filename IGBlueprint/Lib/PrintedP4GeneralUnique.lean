import IGBlueprint.Lib.PrintedP4GeneralLine
import IGBlueprint.Lib.PrintedP4GeneralLocal
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N62_6FinBal
import IGBlueprint.Lib.N79HalfDiscLine
import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.Lib.N5_2T
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.N37_3Opening

/-!
# The line stopped at the exit from a bounded open set does not depend on the choice of nearby data
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.General

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- The completed trace stopped at the exit from an open set is the initial part of the completed
trace up to its first point outside the set. -/
theorem through_exit {V : Set ℂ} (hV : IsOpen V) {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (hr : N5_2.Regular η ζ) :
    (completedTrace η ζ).through (pt '' V)ᶜ = upTo V η ζ := by
  have hF := N5_2.continuousOn_ctFun hr
  have hA : IsClosed ((pt '' V : Set Sph)ᶜ) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap V hV).isClosed_compl
  have hmem : ∀ z : ℂ, pt z ∈ (pt '' V : Set Sph) ↔ z ∈ V := fun z =>
    OnePoint.coe_injective.mem_set_image
  obtain ⟨τ, hτ, h1, h2, h3⟩ := N11_1FinFin.through_spec hF hA
  rw [N5_2.completedTrace_eq, h3]
  set T := exitTime V η ζ with hTdef
  show _ = completedTrace η T
  rw [N5_2.completedTrace_eq]
  have hTζ : T ≤ ζ := min_le_left _ _
  have hIn : ∀ s : ℝ≥0, (s : ℝ≥0∞) < T → η s ∈ V := by
    intro s hs
    by_contra h
    have : T ≤ (s : ℝ≥0∞) := (min_le_right _ _).trans (iInf₂_le s h)
    exact absurd hs (not_lt.2 this)
  have hwhole : (∀ s ∈ unitInterval, N5_2.ctFun η ζ s ∈ (pt '' V : Set Sph)) → τ = 1 := by
    intro h
    by_contra hne
    exact h2 (lt_of_le_of_ne hτ.2 hne) (h τ hτ)
  have hall : τ = 1 → N11_1FinFin.upTo (N5_2.ctFun η ζ) τ = Curve.ofFun (N5_2.ctFun η ζ) := by
    intro e
    unfold N11_1FinFin.upTo
    rw [e]
    simp only [one_mul]
  by_cases hT : T = ⊤
  · have hζ : ζ = ⊤ := top_le_iff.1 (hT ▸ hTζ)
    have e1 : τ = 1 := by
      by_contra hne
      have hτ1 : τ < 1 := lt_of_le_of_ne hτ.2 hne
      refine h2 hτ1 ?_
      unfold N5_2.ctFun
      rw [if_pos hτ1, hζ, min_eq_right le_top, ENNReal.toNNReal_coe]
      exact (hmem _).2 (hIn _ (hT ▸ ENNReal.coe_lt_top))
    rw [hall e1, hT, hζ]
  set t : ℝ≥0 := T.toNNReal with ht
  have htT : (t : ℝ≥0∞) = T := ENNReal.coe_toNNReal hT
  have htζ : (t : ℝ≥0∞) ≤ ζ := htT ▸ hTζ
  set c : ℝ := (t : ℝ) / (1 + t) with hc
  have ht0 : (0 : ℝ) ≤ t := t.2
  have hc0 : 0 ≤ c := div_nonneg ht0 (by linarith)
  have hc1 : c < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hsc : (c / (1 - c)).toNNReal = t := by
    have : c / (1 - c) = t := by
      rw [hc]; field_simp <;> ring
    rw [this, Real.toNNReal_coe]
  have hmono : ∀ u v : ℝ, u ≤ v → v < 1 → (u / (1 - u)).toNNReal ≤ (v / (1 - v)).toNNReal := by
    intro u v huv hv
    refine Real.toNNReal_le_toNNReal ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlt : ∀ u : ℝ, 0 ≤ u → u < c → (u / (1 - u)).toNNReal < t := by
    intro u hu huc
    have hu1 : u < 1 := huc.trans hc1
    have h4 : u / (1 - u) < t := by
      rw [div_lt_iff₀ (by linarith)]
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + t)).1 (hc ▸ huc)
      nlinarith
    exact (Real.toNNReal_lt_iff_lt_coe (div_nonneg hu (by linarith))).2 h4
  -- the value of the clock before `c`
  have hbefore : ∀ u : ℝ, u < 1 → (u / (1 - u)).toNNReal ≤ t →
      N5_2.ctFun η ζ u = pt (η (u / (1 - u)).toNNReal) := by
    intro u hu hut
    unfold N5_2.ctFun
    rw [if_pos hu, min_eq_right ((ENNReal.coe_le_coe.2 hut).trans htζ), ENNReal.toNNReal_coe]
  have hFc : N5_2.ctFun η ζ c = pt (η t) := by
    rw [hbefore c hc1 hsc.le, hsc]
  have hFin : ∀ s ∈ unitInterval, s < c → N5_2.ctFun η ζ s ∈ (pt '' V : Set Sph) := by
    intro s hs hsc'
    have h4 := hlt s hs.1 hsc'
    rw [hbefore s (hsc'.trans hc1) h4.le]
    exact (hmem _).2 (hIn _ (htT ▸ ENNReal.coe_lt_coe.2 h4))
  have hcτ : c ≤ τ := by
    by_contra h
    push Not at h
    exact h2 (h.trans hc1) (hFin τ hτ h)
  by_cases hex : η t ∈ V
  · -- the line has not left the set when it ends
    have hTeq : T = ζ := by
      by_contra hne
      have hTlt : T < ζ := lt_of_le_of_ne hTζ hne
      have hcont : ContinuousOn η {s | (s : ℝ≥0∞) ≤ ζ} := hr.1
      have hnhds : ∀ᶠ s in 𝓝 t, η s ∈ V ∧ (s : ℝ≥0∞) < ζ := by
        have hopen : {s : ℝ≥0 | (s : ℝ≥0∞) < ζ} ∈ 𝓝 t :=
          (isOpen_lt ENNReal.continuous_coe continuous_const).mem_nhds
            (show (t : ℝ≥0∞) < ζ by rw [htT]; exact hTlt)
        have hat : ContinuousAt η t := hcont.continuousAt (mem_of_superset hopen fun s hs => le_of_lt (α := ℝ≥0∞) hs)
        exact (hat.tendsto.eventually (hV.mem_nhds hex)).and hopen
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnhds
      have hle : ((t + (δ / 2).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ T := by
        refine le_min ?_ (le_iInf₂ fun s hs => ?_)
        · refine le_of_lt (hball ?_).2
          rw [NNReal.dist_eq]
          push_cast
          rw [Real.coe_toNNReal _ (by linarith), add_sub_cancel_left, abs_of_pos (by linarith)]
          linarith
        · refine ENNReal.coe_le_coe.2 ?_
          by_contra h
          push Not at h
          rcases lt_or_ge s t with h5 | h5
          · exact hs (hIn s (htT ▸ ENNReal.coe_lt_coe.2 h5))
          · refine hs (hball ?_).1
            rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h5))]
            have h6 := NNReal.coe_lt_coe.2 h
            push_cast at h6
            rw [Real.coe_toNNReal _ (by linarith)] at h6
            linarith
      rw [← htT, ENNReal.coe_le_coe] at hle
      have h7 : (0 : ℝ≥0) < (δ / 2).toNNReal := Real.toNNReal_pos.2 (by linarith)
      exact absurd hle (not_le.2 (lt_add_of_pos_right t h7))
    have e1 : τ = 1 := by
      refine hwhole fun s hs => ?_
      rcases lt_or_ge s c with h4 | h4
      · exact hFin s hs h4
      have hend : (s / (1 - s)).toNNReal ≥ t ∨ s = 1 := by
        rcases lt_or_eq_of_le hs.2 with h5 | h5
        · exact Or.inl (hsc ▸ hmono c s h4 h5)
        · exact Or.inr h5
      have hζt : ζ = (t : ℝ≥0∞) := by rw [htT, hTeq]
      have : N5_2.ctFun η ζ s = pt (η t) := by
        unfold N5_2.ctFun
        rcases lt_or_eq_of_le hs.2 with h5 | h5
        · rcases hend with h6 | h6
          · rw [if_pos h5, hζt, min_eq_left (ENNReal.coe_le_coe.2 h6), ENNReal.toNNReal_coe]
          · exact absurd h6 h5.ne
        · rw [if_neg (by linarith), if_neg (hζt ▸ ENNReal.coe_ne_top), hζt, ENNReal.toNNReal_coe]
      rw [this]
      exact (hmem _).2 hex
    rw [hall e1, hTeq]
  · have e1 : τ = c := by
      refine le_antisymm (le_of_not_gt fun h => ?_) hcτ
      have := h1 c ⟨hc0, hc1.le⟩ h
      rw [hFc] at this
      exact this fun h' => hex ((hmem _).1 h')
    rw [e1]
    unfold N11_1FinFin.upTo
    -- the change of clock
    set φ : ℝ → ℝ := fun u => if c = 0 then u else min 1 (u / c) with hφ
    have hclk : N62_7Fin.Clk φ := by
      by_cases h0 : c = 0
      · have : φ = id := funext fun u => by simp [hφ, h0]
        rw [this]
        exact ⟨monotone_id.monotoneOn _, fun _ h => h, fun u h => ⟨u, h, rfl⟩⟩
      have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm h0)
      have e : φ = fun u => min 1 (u / c) := funext fun u => by simp [hφ, h0]
      rw [e]
      refine ⟨fun u _ v _ huv => min_le_min le_rfl (div_le_div_of_nonneg_right huv hc0),
        fun u hu => ⟨le_min zero_le_one (div_nonneg hu.1 hc0), min_le_left _ _⟩, fun v hv => ?_⟩
      refine ⟨v * c, ⟨mul_nonneg hv.1 hc0, ?_⟩, ?_⟩
      · exact (mul_le_of_le_one_left hc0 hv.2).trans hc1.le
      · show min 1 (v * c / c) = v
        rw [mul_div_cancel_right₀ v h0, min_eq_right hv.2]
    have hcu : ∀ u ∈ Icc (0:ℝ) 1, c * φ u = min c u := by
      intro u hu
      by_cases h0 : c = 0
      · simp [hφ, h0, min_eq_left hu.1]
      have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm h0)
      simp only [hφ, h0, if_false]
      rw [mul_min_of_nonneg _ _ hc0, mul_one, mul_div_cancel₀ u h0]
    have hg : ContinuousOn (fun x => N5_2.ctFun η ζ (c * x)) (Icc 0 1) :=
      hF.comp (continuousOn_const.mul continuousOn_id) fun x hx =>
        ⟨mul_nonneg hc0 hx.1, (mul_le_of_le_one_right hc0 hx.2).trans hc1.le⟩
    refine (N62_7Fin.ofFun_reparam (g := fun x => N5_2.ctFun η ζ (c * x))
      (f := N5_2.ctFun η T) hg hclk fun u hu => ?_).symm
    show N5_2.ctFun η ζ (c * φ u) = N5_2.ctFun η T u
    rw [hcu u hu]
    rcases lt_or_ge u c with h4 | h4
    · have h5 := hlt u hu.1 h4
      have hu1 : u < 1 := h4.trans hc1
      rw [min_eq_right h4.le, hbefore u hu1 h5.le]
      unfold N5_2.ctFun
      rw [if_pos hu1, ← htT, min_eq_right (ENNReal.coe_le_coe.2 h5.le), ENNReal.toNNReal_coe]
    · rw [min_eq_left h4, hFc]
      unfold N5_2.ctFun
      rcases lt_or_eq_of_le hu.2 with h5 | h5
      · have h6 : t ≤ (u / (1 - u)).toNNReal := hsc ▸ hmono c u h4 h5
        rw [if_pos h5, ← htT, min_eq_left (ENNReal.coe_le_coe.2 h6), ENNReal.toNNReal_coe]
      · rw [if_neg (by linarith), if_neg hT]

/-- Two paths which agree up to their common exit have the same stopped trace. -/
theorem upTo_of_stoppedAgree {V : Set ℂ} {η α : ℝ≥0 → ℂ} {ζ ξ : ℝ≥0∞}
    (h : InteractingSLE.RLC.StoppedAgree V η ζ α ξ) : upTo V η ζ = upTo V α ξ := by
  obtain ⟨hT, he⟩ := h
  have e : exitTime V η ζ = exitTime V α ξ := hT
  show completedTrace η (exitTime V η ζ) = completedTrace α (exitTime V α ξ)
  rw [← e, N5_2.completedTrace_eq, N5_2.completedTrace_eq]
  congr 1
  funext u
  unfold N5_2.ctFun
  split_ifs with h1 h2
  · have hle : ((min (exitTime V η ζ) ((u / (1 - u)).toNNReal : ℝ≥0∞)).toNNReal : ℝ≥0∞) ≤
        exitTime V η ζ := ENNReal.coe_toNNReal_le_self.trans (min_le_left _ _)
    rw [he _ hle]
  all_goals first | rfl | rw [he (exitTime V η ζ).toNNReal ENNReal.coe_toNNReal_le_self]

/-- **Two choices of data near `V` give the same line stopped at the exit from `V`.** -/
theorem lineUpTo_unique {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (g : ℝ → ℝ) (S : Set ℝ) (u : ℂ → ℝ) (b : Steps) (V : Set ℂ)
    (hd : NearData g S u b V) (h : Ω → HField)
    (hlaw : HasLawOn P h (gffLaw hWin u)) (x θ : ℝ) (hx : (x : ℂ) ∈ V) (hr : (b.word k x θ).ready)
    (b' : Steps) (hd' : NearData g S u b' V) (X X' : Ω → Curve)
    (hX : LineUpTo k b x θ V hd.open_ P h X) (hX' : LineUpTo k b' x θ V hd.open_ P h X') :
    X =ᵐ[P] X' := by
  obtain ⟨-, F, η, ζ, hF, hfl, hFe, hXe⟩ := hX
  obtain ⟨-, F', η', ζ', hF', hfl', hFe', hXe'⟩ := hX'
  have hb : b.valid := hd.valid
  have hb' : b'.valid := hd'.valid
  have : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  have : IsProbabilityMeasure b'.law := N42_1Fin.prob_law hk hb'
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (win V hd.open_)) := LQGMetric.standardBorelSpace_distOn _
  have hG := N27_4Fin.gff_law hb
  set r : HField → Fld (win V hd.open_) := restrictField (win V hd.open_) with hrdef
  have hW : win V hd.open_ ≤ hWin := inf_le_right
  have hrm : Measurable r := N2_3R.measurable_restrictField hW
  -- the data agree near the closure of `V`
  obtain ⟨N, hN, hNV, hNg⟩ := hd.near
  obtain ⟨N', hN', hNV', hNg'⟩ := hd'.near
  have hxx : x ∈ N ∩ N' := ⟨hNV x (subset_closure hx), hNV' x (subset_closure hx)⟩
  have hbb : ∀ y ∈ N ∩ N', b.value y = b'.value y := fun y hy =>
    (hNg y hy.1).symm.trans (hNg' y hy.2)
  have hVO : ∀ z ∈ closure V, z.im = 0 → z.re ∈ N ∩ N' := by
    intro z hz hz0
    have e : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hz0])
    exact ⟨hNV z.re (by rw [e]; exact hz), hNV' z.re (by rw [e]; exact hz)⟩
  obtain ⟨Q, H', α, ξ, hQ, h0Q, hQ0, hH', hflα, hloc, hstop⟩ :=
    GeneralLocal.flow_local_on hk.1 hk.2 θ x hb hb' (hN.inter hN') hxx hbb hd.open_ hd.isBounded hVO
      b.law hG hfl
  have := hQ
  have hmean := N25_6Fin.mean_spec hb'
  have hmap : Q.map H' = b'.law :=
    N37_3.map_eq_gffLaw (HalfDiscLine.locInt_mean hb') ⟨hQ, hH'.1, hH'.2 _ hmean⟩
  have hH'm : Measurable H' := hH'.1
  -- the field is unchanged on `V`
  have hres : ∀ y, r (H' y) = r y := by
    intro y
    refine DFunLike.ext _ _ fun φ => ?_
    show restrictField (win V hd.open_) (H' y) φ = restrictField (win V hd.open_) y φ
    rw [N2_3R.restrictField_apply hW, N2_3R.restrictField_apply hW]
    have e : ∀ z, (asTest hWin φ) z = φ z := fun z => by
      rw [N2_3R.asTest_eq hW]
      simp [N2_3R.incl, TestFunction.monoCLM_apply, hW]
    refine hloc y _ ?_
    have e' : (⇑(asTest hWin φ) : ℂ → ℝ) = ⇑φ := funext e
    rw [e']
    exact φ.tsupport_subset.trans (inf_le_left : win V hd.open_ ≤ ⟨V, hd.open_⟩)
  have hline' : ∀ᵐ y ∂b'.law, F' (r y) = (b'.line k x θ y).through (pt '' V)ᶜ := by
    filter_upwards [hFe', N62_6Fin.line_eq_of hk.1 hfl', N5_2.ae_continuousOn hfl',
      N5_2.ae_transient hk.1 (N5_2.word_ordered b' k x θ) hfl'] with y h1 h2 h3 h4
    have h2' : b'.line k x θ y = completedTrace (η' y) (ζ' y) := h2
    rw [h2', through_exit hd.open_ ⟨h3, h4⟩]
    exact h1.symm
  rw [← hmap] at hline'
  have hQline := ae_of_ae_map hH'm.aemeasurable hline'
  have hQb : ∀ᵐ y ∂Q, F' (r y) = F (r y) := by
    filter_upwards [hQline, N62_6Fin.line_eq_of hk.1 hflα,
      N5_2.ae_continuousOn hflα, N5_2.ae_transient hk.1 (N5_2.word_ordered b' k x θ) hflα,
      hQ0.ae_le hstop, hQ0.ae_le hFe] with y h1 h2 h3 h3' h4 h5
    have h5' : upTo V (η y) (ζ y) = F (r y) := h5
    rw [hres y] at h1
    rw [h1, h2, through_exit hd.open_ ⟨h3, h3'⟩, ← upTo_of_stoppedAgree h4, h5']
  have hbb' : ∀ᵐ y ∂b.law, F' (r y) = F (r y) := h0Q.ae_le hQb
  have hmapb : ∀ᵐ z ∂b.law.map r, F' z = F z :=
    ae_map_of_ae_comp b.law hrm (p := fun z => F' z = F z) hbb'
  have hac := (local_data_ac g S u b V hd).1
  have hu' : ∀ᵐ z ∂(gffLaw hWin u).map r, F' z = F z := hac.ae_le hmapb
  have hu'' : ∀ᵐ y ∂gffLaw hWin u, F' (r y) = F (r y) := ae_of_ae_map hrm.aemeasurable hu'
  rw [← hlaw.2] at hu''
  have hP := ae_of_ae_map hlaw.1 hu''
  filter_upwards [hP, hXe, hXe'] with ω h1 h2 h3
  rw [h2, h3]
  exact h1.symm

end IGBlueprint.PrintedIV.General
