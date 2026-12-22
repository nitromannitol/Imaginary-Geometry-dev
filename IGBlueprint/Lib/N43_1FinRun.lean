import IGBlueprint.Lib.N43_1FinPre

/-!
# Node 43.1: from the restarted chord to the original one

`map_arc`: the image of an arc. `Rst.claim`: representations of the stretches of the restarted path in
the chart of the cut give the representation of a stretch of the original stage (`Claim`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N28_2Fin (arc arc_eq)
open IGBlueprint.Lib.PathMeasurable (raw)

local notation "I" => unitInterval

/-- The image of an arc in the plane under a chart. -/
theorem map_arc {α : ℝ → ℂ} {r v : ℝ} (h : r ≤ v) (hα : ContinuousOn α (Icc r v)) {F : ℂ → ℂ}
    (hF : ContinuousOn F (α '' Icc r v)) : (arc α r v).map (atInfinity F) = arc (fun x => F (α x)) r v := by
  have hm : ∀ u : I, r + (v - r) * (u : ℝ) ∈ Icc r v := fun u =>
    ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
  have hK : IsCompact (pt '' (α '' Icc r v)) := (isCompact_Icc.image_of_continuousOn hα).image OnePoint.continuous_coe
  have hg : ContinuousOn (atInfinity F) (pt '' (α '' Icc r v)) := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ContinuousWithinAt (fun z => pt (F z)) (α '' Icc r v) z :=
      OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (hF z hz)
    show Tendsto (atInfinity F) (𝓝[pt '' (α '' Icc r v)] (pt z)) _
    have h2 : 𝓝[pt '' (α '' Icc r v)] (pt z) = map pt (𝓝[α '' Icc r v] z) :=
      ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.map_nhdsWithin_eq _ _).symm
    rw [h2, tendsto_map'_iff]
    exact h1
  rw [arc_eq h hα, N17_2Chart.map_ofRaw hK (fun u => ⟨_, ⟨_, hm u, rfl⟩, rfl⟩) hg]
  exact (N1_2.ofFun_eq_ofRaw fun u => rfl).symm

/-- A lower bound at the rational times holds at all times. -/
theorem im_all {a : Stage} (hη : Continuous a.η) {T v : ℝ} (hTv : T < v) {c : ℝ}
    (h : ∀ s : ℚ, (s : ℝ) ∈ Icc T v → c ≤ (tr a s).im) : ∀ s ∈ Icc T v, c ≤ (tr a s).im := by
  have hc : IsClosed {s : ℝ | c ≤ (tr a s).im} :=
    isClosed_le continuous_const (Complex.continuous_im.comp (hη.comp continuous_real_toNNReal))
  have h1 : Ioo T v ⊆ closure (Ioo T v ∩ range ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
  have h2 : closure (Ioo T v ∩ range ((↑) : ℚ → ℝ)) ⊆ {s : ℝ | c ≤ (tr a s).im} :=
    closure_minimal (by rintro _ ⟨hx, q, rfl⟩; exact h q (Ioo_subset_Icc_self hx)) hc
  intro s hs
  have h3 := closure_mono (h1.trans h2)
  rw [closure_Ioo hTv.ne, hc.closure_eq] at h3
  exact h3 hs

namespace Rst

variable {a b : Stage} {T : ℝ≥0} (R : Rst a b T)
include R

theorem inj_tr {s : ℝ≥0} (hs : ((T + s : ℝ≥0) : ℝ≥0∞) < a.life) : InjOn (tr b) (Icc 0 s) := by
  intro x hx y hy hxy
  have h1 : ∀ z : ℝ≥0, a.zipChart T (pt (b.η z)) = pt (a.η (T + z)) :=
    N4_6PathTip.tip_eq_all R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift
  have h2 : ∀ z ∈ Icc (0 : ℝ) s, ((T + z.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := fun z hz =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (by gcongr; exact Real.toNNReal_le_iff_le_coe.2 hz.2)) hs
  have h3 : a.η (T + x.toNNReal) = a.η (T + y.toNNReal) :=
    OnePoint.coe_injective ((h1 _).symm.trans ((congrArg (fun z => a.zipChart T (pt z)) hxy).trans (h1 _)))
  have h4 := add_left_cancel (R.inj (h2 x hx) (h2 y hy) h3)
  rwa [Real.toNNReal_eq_toNNReal_iff hx.1 hy.1] at h4

theorem inj_a {v : ℝ≥0} (hv : (v : ℝ≥0∞) < a.life) : InjOn (tr a) (Icc 0 v) := by
  intro x hx y hy hxy
  have h2 : ∀ z ∈ Icc (0 : ℝ) v, ((z.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := fun z hz =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hz.2)) hv
  have h4 := R.inj (h2 x hx) (h2 y hy) hxy
  rwa [Real.toNNReal_eq_toNNReal_iff hx.1 hy.1] at h4

/-- **The representation of a stretch, from the restarted path.** -/
theorem claim {k : ℝ} {ι : Type} {q : ℕ → ℂ} {w : ι → Window × Window} {h : HField} {r v : ℝ≥0} {n : ℕ}
    {O : Set ℂ} (hTr : T < r) (hrv : r < v)
    (H1 : ∀ t t', 0 < t → t < t' → t' < 1 → (∀ s ∈ Ioc 0 t', b.path.run s ∈ pt '' H) →
      a.unzip T (value (b.path.run t)) ∈ O →
      Hits RepW (.flow k 0 0) 0 q w h O (points hWin) ((b.path.part t t').map (atInfinity (a.unzip T)))) :
    Claim k q w T r v n O (a, h) := by
  intro hv him hrO
  have hηa : Continuous a.η := N4_3Start.eta_continuous R.ga
  have hηb : Continuous b.η := N4_3Start.eta_continuous R.gb
  have hTv : (T : ℝ) < v := NNReal.coe_lt_coe.2 (hTr.trans hrv)
  have him' := im_all hηa hTv him
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨v', hv1, hv2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hv
  have hvv : v < v' := ENNReal.coe_lt_coe.1 hv1
  obtain ⟨s, rfl⟩ := exists_add_of_le hTr.le
  obtain ⟨s', rfl⟩ := exists_add_of_le (hTr.trans hrv).le
  obtain ⟨s'', rfl⟩ := exists_add_of_le ((hTr.trans hrv).trans hvv).le
  have hs : 0 < s := pos_of_lt_add_right hTr
  have hss : s < s' := lt_of_add_lt_add_left hrv
  have hss' : s' < s'' := lt_of_add_lt_add_left hvv
  -- the future in the chart
  have hfut : ∀ y : ℝ, 0 < y → y ≤ s' → tr b y ∈ H ∧ a.unzip T (tr b y) = tr a (T + y) := fun y h0 h1 => by
    have e : (T + y : ℝ).toNNReal = T + y.toNNReal := by
      rw [Real.toNNReal_add T.coe_nonneg h0.le, Real.toNNReal_coe]
    have h2 := R.future (s := y.toNNReal) (Real.toNNReal_pos.2 h0)
      (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (by gcongr; exact Real.toNNReal_le_iff_le_coe.2 h1)) hv) (by
        have h3 := him' (T + y) ⟨by linarith, by push_cast; linarith⟩
        have h4 : 0 < (tr a (T + y)).im := hpos.trans_le h3
        rw [show tr a (T + y) = a.η (T + y.toNNReal) by rw [tr, e]] at h4
        exact h4)
    rw [show tr a (T + y) = a.η (T + y.toNNReal) by rw [tr, e]]
    exact h2
  obtain ⟨t, t', ht, htt, ht1, e1, e2, e3, -⟩ := path_stretch R.gb (NNReal.coe_pos.2 hs) (NNReal.coe_lt_coe.2 hss)
    (NNReal.coe_lt_coe.2 hss') (R.inj_tr hv2)
  obtain ⟨-, -, -, -, -, -, -, -, e4⟩ := path_stretch R.ga (s := ((T + s : ℝ≥0) : ℝ)) (s' := ((T + s' : ℝ≥0) : ℝ))
    (NNReal.coe_pos.2 (hs.trans_le le_add_self)) (NNReal.coe_lt_coe.2 hrv) (NNReal.coe_lt_coe.2 hvv) (R.inj_a hv2)
  have h1 := H1 t t' ht htt ht1 (fun x hx => by
      obtain ⟨y, hy, h2⟩ := e3 x hx
      rw [h2]; exact ⟨_, (hfut y hy.1 hy.2).1, rfl⟩) (by
      rw [e1]
      show a.unzip T (tr b s) ∈ O
      rw [(hfut s (NNReal.coe_pos.2 hs) (NNReal.coe_le_coe.2 hss.le)).2]
      show a.η ((T : ℝ) + s).toNNReal ∈ O
      rw [← NNReal.coe_add, Real.toNNReal_coe]; exact hrO)
  have hb : ContinuousOn (tr b) (Icc (s : ℝ) s') := (hηb.comp continuous_real_toNNReal).continuousOn
  have h0 : ∀ x ∈ Icc (s : ℝ) s', 0 < x ∧ x ≤ s' := fun x hx => ⟨(NNReal.coe_pos.2 hs).trans_le hx.1, hx.2⟩
  have hle : (s : ℝ) ≤ s' := NNReal.coe_le_coe.2 hss.le
  rw [e2, map_arc hle hb (R.unzip_diff.continuousOn.mono (by
    rintro _ ⟨x, hx, rfl⟩; exact (hfut x (h0 x hx).1 (h0 x hx).2).1)),
    arc_congr (β := fun x => tr a (T + x)) hle fun x hx => (hfut x (h0 x hx).1 (h0 x hx).2).2] at h1
  have e5 : cut a (T + s) (T + s') = arc (fun x => tr a (T + x)) s s' := by
    refine e4.trans ?_
    refine congrArg Curve.ofFun (funext fun u => ?_)
    show pt (tr a _) = pt (tr a _)
    congr 2
    push_cast; ring
  rw [e5]; exact h1

end Rst

end IGBlueprint.Lib.N43_1Fin
