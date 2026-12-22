import IGBlueprint.Lib.N10_7FinZip
import IGBlueprint.Bands
import InteractingSLE.Spec.Supplement.GW4IdentHull

/-!
# Node 10.4: continuation charts

`driver_cont`, `driver_zero`: the driver of a generated stage is continuous before the lifetime and starts
at `0`; neither is part of the definition, both follow from the filling clause. `zp_cont`: every
continuation chart (a Jordan substrip, possibly after a slit) is a chart in the sense of `Zp`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_4Fin

open IGBlueprint InteractingSLE
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N10_7Fin (Zp zp_stage)
open QuantumZipper (fwdHull fwdMapInv swallowTime IsForwardSol)

/-- **The driver of a generated stage is continuous before the lifetime.** -/
theorem driver_cont {a : Stage} (hg : a.generated) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < a.life) :
    ContinuousOn a.toDrive.realDriver (Icc 0 (T : ℝ)) := by
  obtain ⟨⟨z, hz, -⟩, -⟩ := hg.1.2.2 T hT
  have h1 : ENNReal.ofReal T < swallowTime a.toDrive.realDriver z := by
    by_contra h
    exact hz.2 ⟨hz.1, not_lt.1 h⟩
  obtain ⟨_, ⟨T', ⟨hT', u, hu, hs⟩, rfl⟩, h2⟩ := lt_sSup_iff.1 h1
  have h3 : (T : ℝ) < T' := ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg T.coe_nonneg).1 h2)
  have h4 : ContinuousOn (fun s => 2 / u s) (Icc 0 T') :=
    continuousOn_const.div hu fun s hs' => (hs s hs').1
  have h5 : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, 2 / u s) (Icc 0 T') := by
    have := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := T')
      (μ := volume) (f := fun s => 2 / u s) (by rw [uIcc_of_le hT']; exact h4.integrableOn_Icc)
    rwa [uIcc_of_le hT'] at this
  have h6 : ContinuousOn (fun t => (z - u t + ∫ s in (0 : ℝ)..t, 2 / u s).re) (Icc 0 T') :=
    Complex.continuous_re.comp_continuousOn ((continuousOn_const.sub hu).add h5)
  refine (h6.congr fun t ht => ?_).mono (Icc_subset_Icc_right h3.le)
  have h7 := (hs t ht).2
  have h8 : z - u t + ∫ s in (0 : ℝ)..t, 2 / u s = ((a.toDrive.realDriver t : ℝ) : ℂ) := by
    rw [h7]; ring
  show _ = (z - u t + ∫ s in (0 : ℝ)..t, 2 / u s).re
  rw [h8, Complex.ofReal_re]

theorem hull_fill {a : Stage} (hg : a.generated) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
    fwdHull a.toDrive.realDriver t = fillH (a.η '' Icc 0 t) := by
  have hA : IsCompact (a.η '' Icc 0 t) := isCompact_Icc.image_of_continuousOn
    (hg.1.2.1.mono fun r hr => (ENNReal.coe_le_coe.2 hr.2).trans ht.le)
  exact (fillH_eq_iff_isFilling_of_isClosed hA.isBounded hA.isClosed
    (fun z hz => hz.1)).1 (hg.1.2.2 t ht)

/-- **The driver of a generated stage starts at the origin.** -/
theorem driver_zero {a : Stage} (hg : a.generated) (h : 0 < a.life) : a.W 0 = 0 := by
  obtain ⟨T, hT0, hT⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  have hT0' : (0 : ℝ) < T := by exact_mod_cast ENNReal.coe_pos.1 hT0
  by_contra hc
  set c := a.W 0 with hcd
  have hc0 : 0 < |c| := abs_pos.2 hc
  set W' : ℝ → ℝ := fun s => a.toDrive.realDriver (max 0 (min s T)) with hW'
  have hW'c : Continuous W' := (driver_cont hg hT).comp_continuous (by fun_prop) fun s =>
    ⟨le_max_left _ _, max_le hT0'.le (min_le_right _ _)⟩
  have hV0 : (fun s => W' s - c) 0 = 0 := by
    simp only [hW', min_eq_left hT0'.le, max_self]
    show a.W (0 : ℝ).toNNReal - c = 0
    rw [Real.toNNReal_zero, sub_self]
  obtain ⟨δ₁, hδ₁, h1⟩ := Theorem14.GW4Ident.eventually_fwdHull_subset_closedBall
    (W := fun s => W' s - c) (hW'c.sub continuous_const) hV0 (ε := |c| / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ s : ℝ≥0, s ≤ T → (s : ℝ) < δ₂ → ‖a.η s‖ ≤ |c| / 4 := by
    have h3 := Metric.continuousOn_iff.1 hg.1.2.1 0 (by simp) (|c| / 4) (by positivity)
    obtain ⟨δ, hδ, h4⟩ := h3
    refine ⟨δ, hδ, fun s hs hsδ => ?_⟩
    have := h4 s ((ENNReal.coe_le_coe.2 hs).trans hT.le) (by
      rw [NNReal.dist_eq]; simpa using hsδ)
    rw [hg.1.1, dist_zero_right] at this
    exact this.le
  set t : ℝ := min δ₁ (min (δ₂ / 2) (T / 2)) with ht
  have ht0 : 0 < t := by positivity
  have htT : t < T := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have htδ : t < δ₂ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  obtain ⟨p, hp⟩ := QuantumZipper.RS.fwdHull_nonempty_of_pos
    (A := fun s => W' s - c) (hW'c.sub continuous_const) hV0 ht0
  have hp1 := h1 t ht0 (min_le_left _ _) hp
  have hp2 : p + c ∈ fwdHull a.toDrive.realDriver t := by
    have e1 := ConformalImageFull.fwdHull_add_const (fun s => W' s - c) c t
    have e2 : (fun s => (fun s => W' s - c) s + c) = W' := by funext s; ring
    rw [e2] at e1
    have e3 : fwdHull W' t = fwdHull a.toDrive.realDriver t :=
      fwdHull_eq_of_eqOn ht0.le htT fun r hr => by
        simp only [hW', min_eq_left hr.2, max_eq_right hr.1]
    rw [← e3, e1]
    exact ⟨p, hp, rfl⟩
  have hp3 : p + c ∈ closedBall (0 : ℂ) (|c| / 4) := by
    have e1 : t = ((t.toNNReal : ℝ≥0) : ℝ) := (Real.coe_toNNReal _ ht0.le).symm
    have e2 : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2
      (by rw [← NNReal.coe_le_coe, ← e1]; exact htT.le)) hT
    rw [e1, hull_fill hg e2] at hp2
    refine fillH_subset_closedBall_zero (closure_minimal ?_ isClosed_closedBall) hp2
    rintro _ ⟨s, hs, rfl⟩
    have h3 : (s : ℝ) ≤ t := by rw [e1]; exact_mod_cast hs.2
    rw [mem_closedBall_zero_iff]
    exact h2 s (by rw [← NNReal.coe_le_coe]; linarith) (by linarith)
  rw [mem_closedBall_zero_iff] at hp1 hp3
  have h4 : ‖(c : ℂ)‖ ≤ ‖p + c‖ + ‖p‖ := by
    calc ‖(c : ℂ)‖ = ‖(p + c) - p‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  rw [Complex.norm_real, Real.norm_eq_abs] at h4
  linarith

/-- **The chart of a slit** is a chart that may glue points of the real line. -/
theorem zp_slit {a : Stage} {t : ℝ≥0} (h : SlitMap a t) : Zp (a.zipChart t) := by
  obtain ⟨hg, ht, ht0, -⟩ := h
  obtain ⟨T, htT, hT⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have htT' : t < T := ENNReal.coe_lt_coe.1 htT
  set b : Stage := ⟨⟨fun s => a.W (min s T), a.V, T⟩, fun s => a.η (min s T)⟩ with hb
  have hrd : ∀ r ∈ Icc (0 : ℝ) T, b.toDrive.realDriver r = a.toDrive.realDriver r := fun r hr => by
    show a.W (min r.toNNReal T) = a.W r.toNNReal
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]
  have hη : ∀ s ≤ T, b.η s = a.η s := fun s hs => by
    show a.η (min s T) = a.η s
    rw [min_eq_left hs]
  have hW : Continuous b.W := by
    have h1 : b.W = fun s : ℝ≥0 => a.toDrive.realDriver (((min s T : ℝ≥0)) : ℝ) := by
      funext s
      show a.W (min s T) = a.W (((min s T : ℝ≥0)) : ℝ).toNNReal
      rw [Real.toNNReal_coe]
    rw [h1]
    exact (driver_cont hg hT).comp_continuous (by fun_prop) fun s =>
      ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (min_le_right _ _)⟩
  have hgb : b.generated := by
    refine ⟨⟨?_, ?_, fun s hs => ?_⟩, fun s hs => ?_, fun s hs => ?_, fun e => ?_⟩
    · rw [hη 0 zero_le]; exact hg.1.1
    · refine (hg.1.2.1.mono fun s (hs : (s : ℝ≥0∞) ≤ T) => hs.trans hT.le).congr fun s hs => ?_
      exact hη s (ENNReal.coe_le_coe.1 hs)
    · have hsT : s < T := ENNReal.coe_lt_coe.1 hs
      have h1 := hg.1.2.2 s ((ENNReal.coe_lt_coe.2 hsT).trans hT)
      have e1 : fwdHull (fun x : ℝ => b.W x.toNNReal) s = fwdHull (fun x : ℝ => a.W x.toNNReal) s :=
        fwdHull_eq_of_eqOn s.coe_nonneg (NNReal.coe_lt_coe.2 hsT) hrd
      have e2 : b.η '' Icc 0 s = a.η '' Icc 0 s := image_congr fun r hr => hη r (hr.2.trans hsT.le)
      rw [e1, e2]
      exact h1
    · rw [hη s (ENNReal.coe_le_coe.1 hs)]
      exact hg.2.1 s (hs.trans hT.le)
    · have h1 : T ≤ s := ENNReal.coe_le_coe.1 hs
      show a.η (min s T) = a.η (min (T : ℝ≥0∞).toNNReal T)
      rw [min_eq_right h1, ENNReal.toNNReal_coe, min_self]
    · exact absurd e ENNReal.coe_ne_top
  have hb0 : b ∈ N10_6Fin.GSt := ⟨hgb, hW, by
    show a.W (min 0 T) = 0
    rw [min_eq_left zero_le]
    exact driver_zero hg (lt_of_le_of_lt zero_le hT)⟩
  have h1 := (zp_stage hb0 ht0 htT).1
  have e : b.zipChart t = a.zipChart t := by
    have e1 : b.unzip t = a.unzip t :=
      fwdMapInv_eq_of_eqOn t.coe_nonneg (NNReal.coe_lt_coe.2 htT') hrd
    unfold Stage.zipChart
    rw [e1]
  rwa [e] at h1

theorem zp_comp {Φ Ψ : SphereMap} (h : Cht Φ) (h' : Zp Ψ) : Zp (Φ ∘ Ψ) where
  cont := h.cont.comp h'.cont h'.maps
  injh := fun p hp q hq e => h'.injh hp hq
    (h.inj (h'.maps (subset_closure hp)) (h'.maps (subset_closure hq)) e)
  up := h.up.comp h'.up
  diff := by
    have h1 : MapsTo (localCoord Ψ) H H := fun z hz => by
      have h2 := h'.up (show pt z ∈ half from ⟨z, hz, rfl⟩)
      rw [h'.pt_eq hz] at h2
      exact N17_2Chart.mem_half.1 h2
    refine (h.diff.comp h'.diff h1).congr fun z hz => ?_
    show value (Φ (Ψ (pt z))) = value (Φ (pt (localCoord Ψ z)))
    rw [h'.pt_eq hz]
  uni := fun p hp q hq e => h'.uni p hp q hq
    (h.inj (h'.maps hp) (h'.maps (subset_closure hq)) e)
  fib := fun y t ht hc p hp q hq => by
    refine h'.fib (Ψ p) t (fun x hx => ⟨(ht hx).1, ?_⟩) hc hp hq
    exact h.inj (h'.maps (ht hx).1) (h'.maps (ht hp).1) (Eq.trans (ht hx).2 (Eq.symm (ht hp).2))

theorem zp_congr {f g : SphereMap} (h : Zp g) (he : EqOn f g (closure half)) : Zp f where
  cont := h.cont.congr he
  injh := h.injh.congr (he.mono subset_closure).symm
  up := h.up.congr (he.mono subset_closure).symm
  diff := h.diff.congr fun z hz => congrArg value (he (subset_closure ⟨z, hz, rfl⟩))
  uni := fun p hp q hq e => h.uni p hp q hq (by rw [← he hp, ← he (subset_closure hq)]; exact e)
  fib := fun y t ht => h.fib y t fun x hx => ⟨(ht hx).1, by
    show g x = y
    rw [← he (ht hx).1]; exact (ht hx).2⟩

theorem cht_sub {g : SphereMap} (h : JordanSubstrip g) : Cht g := by
  obtain ⟨U, hU, hs⟩ := h
  have hb := hs.1.1.1.2.2.1
  refine ⟨hs.1.1.2, hs.2, fun p hp => hU (hb.mapsTo hp), fun z hz => ?_⟩
  refine (hs.1.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun e => ?_).differentiableWithinAt
  obtain ⟨w, -, hw⟩ := hU (hb.mapsTo ⟨z, hz, rfl⟩)
  rw [e] at hw
  exact OnePoint.coe_ne_infty w hw

/-- **Continuation charts.** -/
theorem zp_cont {f : SphereMap} (h : ContinuationChart f) : Zp f := by
  rcases h with h | ⟨g, a, t, hg, ha, he⟩
  · exact (cht_sub h).zp
  · exact zp_congr (zp_comp (cht_sub hg) (zp_slit ha)) he

end IGBlueprint.Lib.N10_4Fin
