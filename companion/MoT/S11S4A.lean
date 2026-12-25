import MoT.SrfGroup
import MoT.S03A5
import MoT.Sk03Bridge

/-!
# 11.S4, part A: good fields on the half-plane, their restrictions, additions and translations

`Good γ J h`: the event of 3.A2 for the length on the open set `J ⊆ ℝ`, and the length has no atoms and full support. It is kept by smaller
edges (`Good.sub`) and continuous additions (`Good.add`), it gives the rule of 3.1 (`Good.rule`), and a free field on `ℍ` with any additive
constant has it on the whole line (`good_free`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11S4

open MoT.Anc MoT.Sk03

variable {γ : ℝ} {I J : Set ℝ} {h : HField}

theorem flat_of_open (hJ : IsOpen J) : FlatEdge hWin J :=
  ⟨hJ, fun _ _ => ⟨1, one_pos, inter_comm _ _⟩⟩

/-- The event of 3.A2, no atoms, full support. -/
structure Good (γ : ℝ) (J : Set ℝ) (h : HField) : Prop where
  op : IsOpen J
  good : EdgeGood γ J h
  supp : diffuseSupport J (edgeLen γ J h)

/-- A measure with a positive continuous density keeps sets of positive mass. -/
theorem lint_pos {m : Measure ℝ} {A S : Set ℝ} (hS : MeasurableSet S) (hAS : A ⊆ S) (hA : 0 < m A) {f : ℝ → ℝ}
    (hf : ContinuousOn f S) (c : ℝ) : 0 < ∫⁻ x in A, ENNReal.ofReal (Real.exp (c * f x)) ∂m := by
  have h1 : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (c * f x))) (m.restrict A) := by
    have h2 : AEMeasurable f (m.restrict A) := (hf.aemeasurable hS).mono_measure (Measure.restrict_mono hAS le_rfl)
    exact (Real.measurable_exp.comp_aemeasurable (h2.const_mul c)).ennreal_ofReal
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h2 := (lintegral_eq_zero_iff' h1).1 h0
  have h3 : ∀ᵐ x ∂m.restrict A, False := h2.mono fun x hx => by
    have : 0 < ENNReal.ofReal (Real.exp (c * f x)) := ENNReal.ofReal_pos.2 (Real.exp_pos _)
    exact this.ne' hx
  have h4 : m.restrict A = 0 := by simpa using h3
  exact hA.ne' (Measure.restrict_eq_zero.1 h4)

/-- The image of a nonempty open set of the line under a continuous injective function contains a nonempty open set. -/
theorem image_open {g : ℝ → ℝ} {B : Set ℝ} (ho : IsOpen B) (hne : B.Nonempty) (hc : ContinuousOn g B) (hi : InjOn g B) :
    ∃ A ⊆ g '' B, IsOpen A ∧ A.Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho x hx
  have hs : Icc x (x + r / 2) ⊆ B := fun y hy => hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have hle : x ≤ x + r / 2 := by linarith
  have h1 : uIcc (g x) (g (x + r / 2)) ⊆ g '' B := by
    refine (intermediate_value_uIcc (by rw [uIcc_of_le hle]; exact hc.mono hs)).trans ?_
    rw [uIcc_of_le hle]; exact image_mono hs
  have hne' : g x ≠ g (x + r / 2) := fun h => by
    have := hi hx (hs (right_mem_Icc.2 hle)) h
    linarith
  exact ⟨Ioo (min (g x) (g (x + r / 2))) (max (g x) (g (x + r / 2))), Ioo_subset_Icc_self.trans h1, isOpen_Ioo,
    nonempty_Ioo.2 (min_lt_max.2 hne')⟩

/-- **The rule of the length** for a good field: 3.A2 and 3.A4 together. -/
theorem Good.rule (H : Good γ J h) (hγ : γ ∈ Ioo 0 2) : EdgeRule γ hWin J h := by
  have hJ := flat_of_open H.op
  intro u hu V ψ I g hψ
  obtain ⟨H1, h1⟩ := MoT.Sk03.A2d_of hγ hJ H.good hu
  obtain ⟨hc, hi, H2, h2⟩ := MoT.S03A4.edge_chart hγ hJ H1 hψ
  have hgJ : MapsTo g I J := fun x hx => (hψ.2.2 x hx).1
  have key : ∀ B ⊆ I, MeasurableSet B → edgeLen γ I (chg γ V ψ (h + regular hWin u)) B =
      ∫⁻ x in g '' B, ENNReal.ofReal (Real.exp (γ / 2 * u x)) ∂edgeLen γ J h := fun B hB hBm => by
    rw [h2 B hB hBm, h1, withDensity_apply _ (hBm.image_of_continuousOn_injOn (hc.mono hB) (hi.mono hB))]
  refine ⟨H2.lim, ⟨fun x => ?_, fun B hB ho hne => ?_⟩, key⟩
  · by_cases hx : x ∈ I
    · rw [key {x} (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]
      exact setLIntegral_measure_zero _ _ (H.supp.1 _)
    · exact measure_mono_null (singleton_subset_iff.2 hx) H2.lim.1
  · rw [key B hB ho.measurableSet]
    have hsub : g '' B ⊆ J := (image_mono hB).trans (mapsTo_iff_image_subset.1 hgJ)
    obtain ⟨A, hA, hAo, hAn⟩ := image_open ho hne (hc.mono hB) (hi.mono hB)
    have hu' : ContinuousOn (fun x : ℝ => u x) J :=
      hu.comp Complex.continuous_ofReal.continuousOn fun x hx => Or.inr ⟨x, hx, rfl⟩
    exact lint_pos hJ.1.measurableSet hsub ((H.supp.2 A (hA.trans hsub) hAo hAn).trans_le (measure_mono hA)) hu' (γ / 2)

/-- Real translations as charts. -/
theorem conf_add (a : ℝ) : Conf (fun z : ℂ => z + a) hWin hWin where
  diff := (differentiable_id.add_const (a : ℂ)).differentiableOn
  inj := (add_left_injective (a : ℂ)).injOn
  maps z hz := by
    show 0 < (z + (a : ℂ)).im
    have : 0 < z.im := hz
    simpa using this

theorem chart_add (a : ℝ) (hI : IsOpen I) (hIJ : ∀ x ∈ I, x + a ∈ J) :
    EdgeChart (fun z : ℂ => z + a) hWin hWin I J (fun x => x + a) := by
  refine ⟨conf_add a, flat_of_open hI, fun x hx => ⟨hIJ x hx, ?_⟩⟩
  have : Continuous fun z : ℂ => z + a := by fun_prop
  have h1 := this.tendsto (x : ℂ)
  rw [Complex.ofReal_add]
  exact h1.mono_left nhdsWithin_le_nhds

theorem chg_zero (γ : ℝ) (h : HField) : chg γ hWin (fun z : ℂ => z + (0 : ℝ)) h = h := by
  have : (fun z : ℂ => z + (0 : ℝ)) = id := by funext z; simp
  rw [this, chg_id]

/-- **Translation**: the length of `h` on the translate. -/
theorem Good.move (H : Good γ J h) (hγ : γ ∈ Ioo 0 2) (a : ℝ) (hI : IsOpen I) (hIJ : ∀ x ∈ I, x + a ∈ J) :
    Good γ I (chg γ hWin (fun z : ℂ => z + a) h) ∧
      ∀ B ⊆ I, MeasurableSet B → edgeLen γ I (chg γ hWin (fun z : ℂ => z + a) h) B = edgeLen γ J h ((fun x => x + a) '' B) := by
  have hψ := chart_add a hI hIJ
  obtain ⟨-, -, H2, h2⟩ := MoT.S03A4.edge_chart hγ (flat_of_open H.op) H.good hψ
  have h3 := (H.rule hγ (fun _ => 0) continuousOn_const _ _ _ _ hψ).2.1
  have h0 : h + regular hWin (fun _ => (0 : ℝ)) = h := by rw [Lib.N25_2.regular_zero, add_zero]
  rw [h0] at h3
  exact ⟨⟨hI, H2, h3⟩, h2⟩

theorem Good.sub (H : Good γ J h) (hγ : γ ∈ Ioo 0 2) (hI : IsOpen I) (hIJ : I ⊆ J) :
    Good γ I h ∧ ∀ B ⊆ I, MeasurableSet B → edgeLen γ I h B = edgeLen γ J h B := by
  have := H.move hγ 0 hI (fun x hx => by rw [add_zero]; exact hIJ hx)
  simpa only [chg_zero, add_zero, image_id'] using this

/-- **Addition** of a function which is continuous up to the edge. -/
theorem Good.add (H : Good γ J h) (hγ : γ ∈ Ioo 0 2) {u : ℂ → ℝ} (hu : ContinuousOn u (points hWin ∪ onLine J)) :
    Good γ J (h + regular hWin u) ∧
      edgeLen γ J (h + regular hWin u) = (edgeLen γ J h).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x)) := by
  obtain ⟨H1, h1⟩ := MoT.Sk03.A2d_of hγ (flat_of_open H.op) H.good hu
  have h3 := (H.rule hγ u hu _ _ _ _ (chart_add 0 H.op fun x hx => by rwa [add_zero])).2.1
  rw [chg_zero] at h3
  exact ⟨⟨H.op, H1, h3⟩, h1⟩

/-- An addition which is bounded above on `B` keeps the length of `B` finite. -/
theorem Good.add_fin (H : Good γ J h) (hγ : γ ∈ Ioo 0 2) {u : ℂ → ℝ} (hu : ContinuousOn u (points hWin ∪ onLine J)) {B : Set ℝ}
    (hB : MeasurableSet B) {M : ℝ} (hM : ∀ x ∈ B, u x ≤ M) (hf : edgeLen γ J h B < ⊤) :
    edgeLen γ J (h + regular hWin u) B < ⊤ := by
  rw [(H.add hγ hu).2, withDensity_apply _ hB]
  refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (Real.exp (γ / 2 * M))) hB fun x hx => ?_).trans_lt ?_
  · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hM x hx) ?_))
    linarith [hγ.1]
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf

/-! ## Regular functions -/

theorem lint {u : ℂ → ℝ} (hu : ContinuousOn u (points hWin)) : LocallyIntegrableOn u (points hWin) := S03S2.loc_cont hu

/-- A free field on `ℍ`, with any additive constant, is good on the whole line. -/
theorem good_free (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField}
    (hG : S03F1.IsFree hWin S03F1.kerH P G) : ∀ᵐ ω ∂P, Good γ univ (G ω) := by
  obtain ⟨X, -, hX⟩ := (S03F1.free_pin .half S03F1.semi_pin.1 hG).2
  have hc : LocGFFEdge hWin univ (P.map fun ω => shift (G ω) (-X ω)) := by
    rw [hX.map_eq]; exact MoT.Sk03.S2b_of.2.1 _ S03F1.semi_pin.1
  have hfl : FlatEdge hWin univ := flat_of_open isOpen_univ
  filter_upwards [ae_of_ae_map hX.meas (MoT.Sk03.A2b_of hγ hfl hc), ae_of_ae_map hX.meas ((MoT.S03A5.diffuse_support hγ).2 _ _ _ hfl hc)] with ω h1 h2
  have h3 : Good γ univ (shift (G ω) (-X ω)) := ⟨isOpen_univ, h1, h2⟩
  have h4 := (h3.add hγ (u := fun _ => X ω) continuousOn_const).1
  have e : shift (G ω) (-X ω) + regular hWin (fun _ => X ω) = G ω := by
    show shift (shift (G ω) (-X ω)) (X ω) = G ω
    refine Lib.N25_2Pin.fld_ext fun φ => ?_
    rw [S03F1.shift_eval, S03F1.shift_eval]; ring
  rwa [e] at h4

end MoT.S11S4
