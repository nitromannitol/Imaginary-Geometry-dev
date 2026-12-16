import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N17_2Glue
import IGBlueprint.Lib.N1_2Tail

/-!
# Node 5.2, step (G): the curve glue

IG.tex 2029-2035: "Thus the meeting is interior. [...] Every legal pair therefore merges at a
finite point, with disjoint initial arcs". Deterministic part: two regular paths with infinite
lifetime, a first contact at an interior point and agreement as curves after it give
`FirstJoin` of the completed curves (`firstJoin_of`).

* `matchCost_comp_zero`, `ofFun_comp`: a curve does not change under a monotone continuous
  reparametrization of `[0,1]` fixing the ends (matchings `(1-a) φ + a id`, as in `N4_3Rep`).
* `part_Phi`: the tail of `ofFun F` after the clock time `Φ(U)` is `F` on `[U, 1]`.
* `top_of_iso`: in `AgreeAsCurvesAfter` with infinite lifetimes both portions are infinite.
* `firstJoin_of`: the glue.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-! ### Reparametrization -/

theorem matchCost_comp_zero (r : RawCurve) {φ : I → I} (hc : Continuous φ) (hm : Monotone φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) : matchCost (r.comp ⟨φ, hc⟩) r = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (matchCost_nonneg _ _)
  obtain ⟨δ, hδ, h⟩ := unif r hε
  set a := min (δ / 2) 1 with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := min_le_right _ _
  have haδ : a ≤ δ / 2 := min_le_left _ _
  have hmem : ∀ u : I, (1 - a) * (φ u : ℝ) + a * u ∈ Icc (0 : ℝ) 1 := fun u => by
    have a0 := (φ u).2.1
    have a1 := (φ u).2.2
    have b0 := u.2.1
    have b1 := u.2.2
    constructor <;> nlinarith
  let m : I → I := fun u => projIcc (0 : ℝ) 1 zero_le_one ((1 - a) * (φ u : ℝ) + a * u)
  have hcoe : ∀ u, (m u : ℝ) = (1 - a) * (φ u : ℝ) + a * u := fun u => by
    show ((projIcc (0 : ℝ) 1 zero_le_one _ : I) : ℝ) = _
    rw [projIcc_of_mem _ (hmem u)]
  have hsm : StrictMono m := fun u v huv => by
    show (m u : ℝ) < m v
    rw [hcoe, hcoe]
    have h2 : (φ u : ℝ) ≤ φ v := hm huv.le
    have h3 : (u : ℝ) < v := huv
    nlinarith
  have hms : Function.Surjective m := by
    refine surj_of (continuous_projIcc.comp ((continuous_const.mul
      (continuous_subtype_val.comp hc)).add (continuous_const.mul continuous_subtype_val)))
      (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [hcoe, h0]
      simp
    · rw [hcoe, h1]
      simp
  let e : I ≃o I := StrictMono.orderIsoOfSurjective m hsm hms
  have he : ∀ u, e u = m u := fun u =>
    congrFun (StrictMono.coe_orderIsoOfSurjective m hsm hms) u
  refine (matchCost_le_mc _ _ e).trans ((mc_le _ _ _ fun u => ?_).trans
    (le_of_eq (zero_add ε).symm))
  show sdist (r (φ u)) (r (e u)) ≤ ε
  rw [he]
  refine (h _ _ ?_).le
  rw [hcoe]
  have a0 := (φ u).2.1
  have a1 := (φ u).2.2
  have b0 := u.2.1
  have b1 := u.2.2
  rw [abs_lt]
  constructor <;> nlinarith

theorem ofFun_congr {f g : ℝ → Sph} (h : ∀ u ∈ I, f u = g u) :
    Curve.ofFun f = Curve.ofFun g := by
  unfold Curve.ofFun
  have e : (fun p : RawCurve => ∀ u : I, p u = f u) = fun p => ∀ u : I, p u = g u := by
    funext p
    exact propext (forall_congr' fun u => by rw [h u u.2])
  rw [e]

theorem ofFun_raw (q : RawCurve) :
    Curve.ofFun (fun x => q (projIcc 0 1 zero_le_one x)) = Curve.ofRaw q := by
  unfold Curve.ofFun
  congr 1
  have hs := Classical.epsilon_spec
    (p := fun p : RawCurve => ∀ u : I, p u = q (projIcc 0 1 zero_le_one u))
    ⟨q, fun u => by rw [projIcc_val]⟩
  ext u
  rw [hs u, projIcc_val]

/-- **A curve does not change under a monotone reparametrization fixing the ends.** -/
theorem ofFun_comp {F : ℝ → Sph} (hF : ContinuousOn F I) {φ : ℝ → ℝ}
    (hmap : ∀ u ∈ I, φ u ∈ I) (hc : ContinuousOn φ I) (hm : MonotoneOn φ I) (h0 : φ 0 = 0)
    (h1 : φ 1 = 1) : Curve.ofFun (F ∘ φ) = Curve.ofFun F := by
  set R : RawCurve := Classical.epsilon fun p : RawCurve => ∀ u : I, p u = F u with hRdef
  have hR : ∀ u : I, R u = F u := N1_2.ofFun_spec hF
  let φI : I → I := fun u => ⟨φ u, hmap u u.2⟩
  have hφc : Continuous φI :=
    (hc.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _
  have hφm : Monotone φI := fun u v huv => hm u.2 v.2 huv
  have hφ0 : φI 0 = 0 := Subtype.ext h0
  have hφ1 : φI 1 = 1 := Subtype.ext h1
  have e1 : Curve.ofFun (F ∘ φ) =
      Curve.ofFun (fun x => (R.comp ⟨φI, hφc⟩) (projIcc 0 1 zero_le_one x)) := by
    refine ofFun_congr fun x hx => ?_
    rw [projIcc_of_mem _ hx]
    show F (φ x) = R (φI ⟨x, hx⟩)
    rw [hR]
  rw [e1, ofFun_raw]
  exact Quot.sound (matchCost_comp_zero R hφc hφm hφ0 hφ1)

/-! ### Tails -/

/-- The raw curve of `ofFun F`. -/
def rawOf (F : ℝ → Sph) : RawCurve := Classical.epsilon fun p : RawCurve => ∀ u : I, p u = F u

theorem run_Phi {F : ℝ → Sph} (hF : ContinuousOn F I) (hL : 0 < Curve.clock (rawOf F) 1)
    (u : I) : (Curve.ofFun F).run (Phi (rawOf F) u) = F u := by
  rw [N1_2.run_eq_rep]
  show (Curve.ofRaw (rawOf F)).rep _ = _
  rw [N1_1.rep_ofRaw_Phi hL]
  exact N1_2.ofFun_spec hF u

/-- **The tail of `ofFun F` after the clock time `Φ(U)`** is `F` on `[U, 1]`. -/
theorem part_Phi {F : ℝ → Sph} (hF : ContinuousOn F I) (hL : 0 < Curve.clock (rawOf F) 1)
    (U : I) (hs : (Phi (rawOf F) U : ℝ) < 1) :
    (Curve.ofFun F).part (Phi (rawOf F) U) 1 =
      Curve.ofFun (fun x => F (U + (1 - U) * x)) := by
  set s : ℝ := (Phi (rawOf F) U : ℝ) with hs_def
  have hU0 := U.2.1
  have hU1 := U.2.2
  have h1s : 0 < 1 - s := by linarith
  let w : ℝ → I := fun x => projIcc 0 1 zero_le_one ((U : ℝ) + (1 - U) * x)
  have hw : ∀ x ∈ I, ((w x : I) : ℝ) = U + (1 - U) * x := fun x hx => by
    show ((projIcc (0 : ℝ) 1 zero_le_one _ : I) : ℝ) = _
    rw [projIcc_of_mem]
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.1, hx.2]⟩
  have hUw : ∀ x, 0 ≤ x → U ≤ w x := fun x hx => by
    have : projIcc (0 : ℝ) 1 zero_le_one (U : ℝ) = U := projIcc_val zero_le_one U
    rw [← this]
    exact monotone_projIcc zero_le_one (by nlinarith)
  let φ : ℝ → ℝ := fun x => ((Phi (rawOf F) (w x) : ℝ) - s) / (1 - s)
  have hwc : Continuous w := continuous_projIcc.comp
    (continuous_const.add (continuous_const.mul continuous_id))
  have hφc : Continuous φ :=
    ((continuous_subtype_val.comp ((Phi_continuous _).comp hwc)).sub continuous_const).div_const _
  have hsw : ∀ x, 0 ≤ x → s ≤ Phi (rawOf F) (w x) := fun x hx => Phi_mono _ (hUw x hx)
  have hmap : ∀ x ∈ I, φ x ∈ I := fun x hx => by
    have a1 := hsw x hx.1
    have a2 := (Phi (rawOf F) (w x)).2.2
    exact ⟨div_nonneg (by linarith) h1s.le, (div_le_one h1s).2 (by linarith)⟩
  have hmono : MonotoneOn φ I := fun x hx y hy hxy => by
    have hwm : w x ≤ w y := monotone_projIcc zero_le_one (by nlinarith)
    have := Phi_mono (rawOf F) hwm
    have h' : (Phi (rawOf F) (w x) : ℝ) ≤ Phi (rawOf F) (w y) := this
    exact div_le_div_of_nonneg_right (by linarith) h1s.le
  have h0 : φ 0 = 0 := by
    show ((Phi (rawOf F) (w 0) : ℝ) - s) / (1 - s) = 0
    have : w 0 = U := by
      show projIcc (0 : ℝ) 1 zero_le_one ((U : ℝ) + (1 - U) * 0) = U
      rw [mul_zero, add_zero, projIcc_val]
    rw [this, sub_self, zero_div]
  have h1 : φ 1 = 1 := by
    show ((Phi (rawOf F) (w 1) : ℝ) - s) / (1 - s) = 1
    have : w 1 = 1 := by
      show projIcc (0 : ℝ) 1 zero_le_one ((U : ℝ) + (1 - U) * 1) = 1
      rw [show (U : ℝ) + (1 - U) * 1 = 1 by ring]
      exact Subtype.ext (by rw [projIcc_of_mem _ ⟨zero_le_one, le_rfl⟩]; rfl)
    rw [this, Phi_one _ hL]
    exact div_self h1s.ne'
  have e1 : Curve.ofFun (fun x => F (U + (1 - U) * x)) =
      Curve.ofFun ((fun x => (Curve.ofFun F).run (s + (1 - s) * x)) ∘ φ) := by
    refine ofFun_congr fun x hx => ?_
    show F _ = (Curve.ofFun F).run (s + (1 - s) * φ x)
    have : s + (1 - s) * φ x = Phi (rawOf F) (w x) := by
      show s + (1 - s) * (((Phi (rawOf F) (w x) : ℝ) - s) / (1 - s)) = _
      field_simp
      ring
    rw [this, run_Phi hF hL, hw x hx]
  have hGc : ContinuousOn (fun x => (Curve.ofFun F).run (s + (1 - s) * x)) I :=
    ((N17_2Window.continuous_run _).comp (continuous_const.add
      (continuous_const.mul continuous_id))).continuousOn
  rw [e1, ofFun_comp hGc hmap hφc.continuousOn hmono h0 h1]
  rfl

/-! ### The completed curve with infinite lifetime -/

theorem ctFun_lt {η : ℝ≥0 → ℂ} {u : ℝ} (hu : u < 1) :
    ctFun η ⊤ u = pt (η (u / (1 - u)).toNNReal) := by
  simp only [ctFun]
  rw [if_pos hu, min_eq_right le_top, ENNReal.toNNReal_coe]

theorem ctFun_one (η : ℝ≥0 → ℂ) : ctFun η ⊤ 1 = pole := by simp [ctFun]

theorem ctFun_psi (η : ℝ≥0 → ℂ) (σ : ℝ≥0) : ctFun η ⊤ (N1_2.psi σ) = pt (η σ) := by
  rw [ctFun_lt (N1_2.psi_lt_one (NNReal.coe_nonneg σ)), N1_2.psi_ratio (NNReal.coe_nonneg σ),
    Real.toNNReal_coe]

theorem clock_pos {η : ℝ≥0 → ℂ} (hr : Regular η ⊤) : 0 < Curve.clock (rawOf (ctFun η ⊤)) 1 := by
  rcases (clock_nonneg (rawOf (ctFun η ⊤)) 1).lt_or_eq with h | h
  · exact h
  · exfalso
    have h01 := eq_of_clock_eq (rawOf (ctFun η ⊤)) (I_le.2 (by simp))
      ((clock_zero _).trans h)
    rw [show rawOf (ctFun η ⊤) 0 = ctFun η ⊤ ((0 : I) : ℝ) from
        N1_2.ofFun_spec (continuousOn_ctFun hr) 0,
      show rawOf (ctFun η ⊤) 1 = ctFun η ⊤ ((1 : I) : ℝ) from
        N1_2.ofFun_spec (continuousOn_ctFun hr) 1, Set.Icc.coe_one, ctFun_one,
      Set.Icc.coe_zero, ctFun_lt one_pos] at h01
    exact OnePoint.coe_ne_infty _ h01

/-- One completed curve at the clock time of `η σ₀`: the time, the point, the earlier points, and
the tail. -/
theorem side {η : ℝ≥0 → ℂ} (hr : Regular η ⊤) (h0 : η 0 ∉ H) {σ₀ : ℝ≥0} (hσ : η σ₀ ∈ H) :
    ∃ s : ℝ, s ∈ Ioo 0 1 ∧ (completedTrace η ⊤).run s = pt (η σ₀) ∧
      (∀ v ∈ Ico 0 s, ∃ σ : ℝ≥0, σ < σ₀ ∧ (completedTrace η ⊤).run v = pt (η σ)) ∧
      (completedTrace η ⊤).part s 1 =
        Curve.ofFun (fun x => ctFun η ⊤ (N1_2.psi σ₀ + (1 - N1_2.psi σ₀) * x)) := by
  have hF := continuousOn_ctFun hr
  have hL := clock_pos hr
  set p := rawOf (ctFun η ⊤) with hp
  have hpu : ∀ u : I, p u = ctFun η ⊤ u := N1_2.ofFun_spec hF
  let U : I := ⟨N1_2.psi σ₀, N1_2.psi_mem σ₀.2⟩
  have hU : p U = pt (η σ₀) := (hpu U).trans (ctFun_psi η σ₀)
  have hne0 : Phi p U ≠ 0 := fun h => by
    have := eq_of_Phi_eq p hL (h.trans (Phi_zero p hL).symm)
    rw [hU, hpu, Set.Icc.coe_zero, ctFun_lt one_pos] at this
    simp only [sub_zero, div_one, Real.toNNReal_zero] at this
    exact h0 (OnePoint.coe_injective this ▸ hσ)
  have hne1 : Phi p U ≠ 1 := fun h => by
    have := eq_of_Phi_eq p hL (h.trans (Phi_one p hL).symm)
    rw [hU, hpu, Set.Icc.coe_one, ctFun_one] at this
    exact OnePoint.coe_ne_infty _ this
  have hs0 : (0 : ℝ) < Phi p U :=
    lt_of_le_of_ne (Phi p U).2.1 fun h => hne0 (Subtype.ext h.symm)
  have hs1 : (Phi p U : ℝ) < 1 :=
    lt_of_le_of_ne (Phi p U).2.2 fun h => hne1 (Subtype.ext h)
  refine ⟨Phi p U, ⟨hs0, hs1⟩, ?_, fun v hv => ?_, ?_⟩
  · rw [completedTrace_eq, run_Phi hF hL]
    exact ctFun_psi η σ₀
  · have hvI : v ∈ I := ⟨hv.1, hv.2.le.trans hs1.le⟩
    obtain ⟨u, hu⟩ := Phi_surj p hL ⟨v, hvI⟩
    have hlt : (u : ℝ) < N1_2.psi σ₀ := by
      by_contra hge
      have h1 : U ≤ u := I_le.2 (not_lt.1 hge)
      have h2 := Phi_mono p h1
      rw [hu] at h2
      exact absurd (I_le.1 h2) (not_le.2 hv.2)
    have hu1 : (u : ℝ) < 1 := hlt.trans (N1_2.psi_lt_one σ₀.2)
    refine ⟨((u : ℝ) / (1 - u)).toNNReal, ?_, ?_⟩
    · rw [Real.toNNReal_lt_iff_lt_coe (div_nonneg u.2.1 (by linarith))]
      have := N1_2.ratio_lt u.2.1 hlt (N1_2.psi_lt_one σ₀.2)
      rwa [N1_2.psi_ratio (NNReal.coe_nonneg σ₀)] at this
    · have : v = ((Phi p u : I) : ℝ) := by rw [hu]
      rw [this, completedTrace_eq, run_Phi hF hL, ctFun_lt hu1]
  · rw [completedTrace_eq]
    exact part_Phi hF hL U hs1

/-! ### Agreement with infinite lifetimes -/

theorem top_of_iso {s₀ t₀ : ℝ≥0} {a c : ℝ≥0∞}
    (e : {s : ℝ≥0 // s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ a} ≃o {t : ℝ≥0 // t₀ ≤ t ∧ (t : ℝ≥0∞) ≤ c})
    (ha : a = ⊤) (hc : (t₀ : ℝ≥0∞) ≤ c) : c = ⊤ := by
  subst ha
  by_contra hne
  let m : {t : ℝ≥0 // t₀ ≤ t ∧ (t : ℝ≥0∞) ≤ c} :=
    ⟨c.toNNReal, ENNReal.le_toNNReal_of_coe_le hc hne, ENNReal.coe_toNNReal_le_self⟩
  have hmax : ∀ y, y ≤ m := fun y => ENNReal.le_toNNReal_of_coe_le y.2.2 hne
  have hx1 : s₀ ≤ (e.symm m).1 + 1 := (e.symm m).2.1.trans le_self_add
  have hy : e ⟨(e.symm m).1 + 1, hx1, le_top⟩ ≤ e (e.symm m) := by
    rw [e.apply_symm_apply]
    exact hmax _
  have h2 : (e.symm m).1 + 1 ≤ (e.symm m).1 := e.le_iff_le.1 hy
  exact absurd h2 (not_le.2 (lt_add_one _))

/-- **Equal tails**: an order isomorphism of the times after `s₀` and `t₀` matching the two paths
gives equal tails of the completed curves (reparametrization `φ`). -/
theorem tails_eq {η₁ η₂ : ℝ≥0 → ℂ} (h₁ : Regular η₁ ⊤) {s₀ t₀ : ℝ≥0}
    (e : {s : ℝ≥0 // s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ ⊤} ≃o {t : ℝ≥0 // t₀ ≤ t ∧ (t : ℝ≥0∞) ≤ ⊤})
    (he : ∀ s, η₂ (e s) = η₁ s) :
    Curve.ofFun (fun x => ctFun η₁ ⊤ (N1_2.psi s₀ + (1 - N1_2.psi s₀) * x)) =
      Curve.ofFun (fun x => ctFun η₂ ⊤ (N1_2.psi t₀ + (1 - N1_2.psi t₀) * x)) := by
  set U : ℝ := N1_2.psi s₀ with hUdef
  set V : ℝ := N1_2.psi t₀ with hVdef
  have hU0 : 0 ≤ U := (N1_2.psi_mem (NNReal.coe_nonneg s₀)).1
  have hU1 : U < 1 := N1_2.psi_lt_one (NNReal.coe_nonneg s₀)
  have hV0 : 0 ≤ V := (N1_2.psi_mem (NNReal.coe_nonneg t₀)).1
  have hV1 : V < 1 := N1_2.psi_lt_one (NNReal.coe_nonneg t₀)
  have hUpos : (0 : ℝ) < 1 - U := by linarith
  have hVpos : (0 : ℝ) < 1 - V := by linarith
  have hUs : U / (1 - U) = s₀ := N1_2.psi_ratio (NNReal.coe_nonneg s₀)
  have hVt : V / (1 - V) = t₀ := N1_2.psi_ratio (NNReal.coe_nonneg t₀)
  have hw0 : ∀ x : ℝ, 0 ≤ x → V ≤ V + (1 - V) * x := fun x hx => by nlinarith
  have hw1 : ∀ x : ℝ, x < 1 → V + (1 - V) * x < 1 := fun x hx => by nlinarith
  have hrat : ∀ x : ℝ, 0 ≤ x → x < 1 →
      (t₀ : ℝ) ≤ (V + (1 - V) * x) / (1 - (V + (1 - V) * x)) := fun x hx0 hx1 => by
    rw [← hVt]
    exact N1_2.ratio_le hV0 (hw0 x hx0) (hw1 x hx1)
  -- the time on the second path at the parameter `x`
  obtain ⟨tt, htt_def⟩ : ∃ f : ℝ → ℝ≥0, ∀ x,
      f x = max t₀ ((V + (1 - V) * x) / (1 - (V + (1 - V) * x))).toNNReal :=
    ⟨_, fun _ => rfl⟩
  have htt0 : ∀ x, t₀ ≤ tt x := fun x => by
    rw [htt_def]
    exact le_max_left _ _
  have htt : ∀ x : ℝ, 0 ≤ x → x < 1 →
      tt x = ((V + (1 - V) * x) / (1 - (V + (1 - V) * x))).toNNReal := fun x hx0 hx1 => by
    rw [htt_def]
    exact max_eq_right (NNReal.le_toNNReal_of_coe_le (hrat x hx0 hx1))
  have htt_mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y < 1 → tt x ≤ tt y := fun x y hx hxy hy => by
    rw [htt_def, htt_def]
    refine max_le_max le_rfl (Real.toNNReal_le_toNNReal ?_)
    exact N1_2.ratio_le (by nlinarith) (by nlinarith) (hw1 y hy)
  -- the corresponding time on the first path
  obtain ⟨σ, hσ_def⟩ : ∃ f : ℝ → ℝ≥0, ∀ x, f x = (e.symm ⟨tt x, htt0 x, le_top⟩).1 :=
    ⟨_, fun _ => rfl⟩
  have hσ0 : ∀ x, s₀ ≤ σ x := fun x => by
    rw [hσ_def]
    exact (e.symm _).2.1
  have hσ_mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y < 1 → σ x ≤ σ y := fun x y hx hxy hy => by
    rw [hσ_def, hσ_def]
    exact Subtype.coe_le_coe.2 (e.symm.monotone (Subtype.mk_le_mk.2 (htt_mono x y hx hxy hy)))
  have hσ_t : ∀ x (t : {t : ℝ≥0 // t₀ ≤ t ∧ (t : ℝ≥0∞) ≤ ⊤}), tt x = t.1 →
      σ x = (e.symm t).1 := fun x t h => by
    have : (⟨tt x, htt0 x, le_top⟩ : {t : ℝ≥0 // t₀ ≤ t ∧ (t : ℝ≥0∞) ≤ ⊤}) = t := Subtype.ext h
    rw [hσ_def, this]
  have hη : ∀ x, η₂ (tt x) = η₁ (σ x) := fun x => by
    have := he (e.symm ⟨tt x, htt0 x, le_top⟩)
    rw [e.apply_symm_apply] at this
    rw [hσ_def]
    exact this
  -- the reparametrization
  obtain ⟨φ, hφ_def⟩ : ∃ f : ℝ → ℝ, ∀ x,
      f x = if x < 1 then (N1_2.psi (σ x : ℝ) - U) / (1 - U) else 1 := ⟨_, fun _ => rfl⟩
  have hφlt : ∀ x, x < 1 → φ x = (N1_2.psi (σ x : ℝ) - U) / (1 - U) := fun x hx => by
    rw [hφ_def, if_pos hx]
  have hφ1 : φ 1 = 1 := by rw [hφ_def, if_neg (lt_irrefl 1)]
  have hpsiσ : ∀ x, U ≤ N1_2.psi (σ x : ℝ) := fun x =>
    N1_2.psi_le (NNReal.coe_nonneg s₀) (NNReal.coe_le_coe.2 (hσ0 x))
  have hpsiσ1 : ∀ x, N1_2.psi (σ x : ℝ) < 1 := fun x => N1_2.psi_lt_one (NNReal.coe_nonneg _)
  have hmap : ∀ x ∈ I, φ x ∈ I := fun x _ => by
    rcases lt_or_ge x 1 with h | h
    · rw [hφlt x h]
      have a1 := hpsiσ x
      have a2 := hpsiσ1 x
      exact ⟨div_nonneg (by linarith) hUpos.le, (div_le_one hUpos).2 (by linarith)⟩
    · rw [hφ_def, if_neg (not_lt.2 h)]
      exact ⟨zero_le_one, le_rfl⟩
  have hmono : MonotoneOn φ I := fun x hx y _ hxy => by
    rcases lt_or_ge y 1 with h | h
    · rw [hφlt x (lt_of_le_of_lt hxy h), hφlt y h]
      refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) hUpos.le
      exact N1_2.psi_le (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (hσ_mono x y hx.1 hxy h))
    · rw [hφ_def y, if_neg (not_lt.2 h)]
      exact (hmap x hx).2
  have hφ0 : φ 0 = 0 := by
    rw [hφlt 0 one_pos]
    have h1 : tt 0 = t₀ := by
      rw [htt 0 le_rfl one_pos, mul_zero, add_zero, hVt, Real.toNNReal_coe]
    have h2 : σ 0 = s₀ := by
      rw [hσ_t 0 ⟨t₀, le_rfl, le_top⟩ h1]
      refine le_antisymm ?_ (e.symm _).2.1
      have : e.symm ⟨t₀, le_rfl, le_top⟩ ≤ ⟨s₀, le_rfl, le_top⟩ :=
        e.symm_apply_le.2 (Subtype.coe_le_coe.1 (e ⟨s₀, le_rfl, le_top⟩).2.1)
      exact Subtype.coe_le_coe.2 this
    rw [h2, sub_self, zero_div]
  -- the two tails agree pointwise after the reparametrization
  have hG : ∀ x ∈ I, ctFun η₂ ⊤ (V + (1 - V) * x) = ctFun η₁ ⊤ (U + (1 - U) * φ x) := by
    intro x hx
    rcases lt_or_ge x 1 with hx1 | hx1
    · have h3 : U + (1 - U) * φ x = N1_2.psi (σ x : ℝ) := by
        rw [hφlt x hx1, mul_comm, div_mul_cancel₀ _ hUpos.ne']
        ring
      rw [h3, ctFun_psi, ctFun_lt (hw1 x hx1), ← htt x hx.1 hx1, hη]
    · obtain rfl : x = 1 := le_antisymm hx.2 hx1
      rw [hφ1, show V + (1 - V) * 1 = 1 by ring, show U + (1 - U) * 1 = 1 by ring, ctFun_one,
        ctFun_one]
  -- continuity of the reparametrization: monotone and onto
  have hφI_mono : Monotone (fun u : I => (⟨φ u, hmap u u.2⟩ : I)) := fun u v huv =>
    hmono u.2 v.2 huv
  have hφI_surj : Function.Surjective (fun u : I => (⟨φ u, hmap u u.2⟩ : I)) := by
    rintro ⟨y, hy⟩
    rcases lt_or_ge y 1 with hy1 | hy1
    · obtain ⟨wv, hwv⟩ : ∃ w : ℝ, w = U + (1 - U) * y := ⟨_, rfl⟩
      have hwv0 : U ≤ wv := by
        rw [hwv]
        nlinarith [hy.1]
      have hwv1 : wv < 1 := by
        rw [hwv]
        nlinarith
      have hρ : (s₀ : ℝ) ≤ wv / (1 - wv) := by
        rw [← hUs]
        exact N1_2.ratio_le hU0 hwv0 hwv1
      obtain ⟨ρ, hρdef⟩ : ∃ r : ℝ≥0, r = (wv / (1 - wv)).toNNReal := ⟨_, rfl⟩
      have hρs : s₀ ≤ ρ := by
        rw [hρdef]
        exact NNReal.le_toNNReal_of_coe_le hρ
      have hρv : (ρ : ℝ) = wv / (1 - wv) := by
        rw [hρdef]
        exact Real.coe_toNNReal _ ((NNReal.coe_nonneg s₀).trans hρ)
      obtain ⟨ts, hts⟩ : ∃ t : {t : ℝ≥0 // t₀ ≤ t ∧ (t : ℝ≥0∞) ≤ ⊤},
          t = e ⟨ρ, hρs, le_top⟩ := ⟨_, rfl⟩
      have hpV : V ≤ N1_2.psi (ts.1 : ℝ) :=
        N1_2.psi_le (NNReal.coe_nonneg t₀) (NNReal.coe_le_coe.2 ts.2.1)
      have hp1 : N1_2.psi (ts.1 : ℝ) < 1 := N1_2.psi_lt_one (NNReal.coe_nonneg _)
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (N1_2.psi (ts.1 : ℝ) - V) / (1 - V) := ⟨_, rfl⟩
      have hx0 : 0 ≤ x := by
        rw [hx]
        exact div_nonneg (by linarith) hVpos.le
      have hx1 : x < 1 := by
        rw [hx]
        exact (div_lt_one hVpos).2 (by linarith)
      have hwx : V + (1 - V) * x = N1_2.psi (ts.1 : ℝ) := by
        rw [hx, mul_comm, div_mul_cancel₀ _ hVpos.ne']
        ring
      have httx : tt x = ts.1 := by
        rw [htt x hx0 hx1, hwx, N1_2.psi_ratio (NNReal.coe_nonneg _), Real.toNNReal_coe]
      have hσx : σ x = ρ := by
        rw [hσ_t x ts httx, hts, e.symm_apply_apply]
      refine ⟨⟨x, hx0, hx1.le⟩, Subtype.ext ?_⟩
      show φ x = y
      rw [hφlt x hx1, hσx, hρv, N1_2.psi_of_ratio hwv1, hwv,
        show U + (1 - U) * y - U = y * (1 - U) by ring, mul_div_assoc, div_self hUpos.ne',
        mul_one]
    · refine ⟨⟨1, zero_le_one, le_rfl⟩, Subtype.ext ?_⟩
      show φ 1 = y
      rw [hφ1]
      exact le_antisymm hy1 hy.2
  have hφI_c : Continuous (fun u : I => (⟨φ u, hmap u u.2⟩ : I)) :=
    hφI_mono.continuous_of_surjective hφI_surj
  have hφc : ContinuousOn φ I :=
    continuousOn_iff_continuous_restrict.2 (continuous_subtype_val.comp hφI_c)
  have hF : ContinuousOn (fun y => ctFun η₁ ⊤ (U + (1 - U) * y)) I := by
    refine (continuousOn_ctFun h₁).comp (continuous_const.add
      (continuous_const.mul continuous_id)).continuousOn fun y hy => ?_
    show U + (1 - U) * y ∈ I
    refine ⟨?_, ?_⟩ <;> nlinarith [hy.1, hy.2]
  have e1 : Curve.ofFun (fun x => ctFun η₂ ⊤ (V + (1 - V) * x)) =
      Curve.ofFun ((fun y => ctFun η₁ ⊤ (U + (1 - U) * y)) ∘ φ) :=
    ofFun_congr fun x hx => hG x hx
  rw [e1, ofFun_comp hF hmap hφc hmono hφ0 hφ1]

/-! ### The glue -/

/-- **(G)**: a first contact at an interior point, with agreement as curves afterwards and
infinite lifetimes, gives `FirstJoin` of the completed curves. -/
theorem firstJoin_of {η₁ η₂ : ℝ≥0 → ℂ} (h₁ : Regular η₁ ⊤) (h₂ : Regular η₂ ⊤)
    (h0₁ : η₁ 0 ∉ H) (h0₂ : η₂ 0 ∉ H) {s₀ t₀ : ℝ≥0}
    (hF : InteractingSLE.IsFirstContact η₁ ⊤ η₂ ⊤ s₀ t₀) (hH : η₁ s₀ ∈ H)
    (hA : InteractingSLE.AgreeAsCurvesAfter η₁ ⊤ s₀ η₂ ⊤ t₀) :
    FirstJoin (completedTrace η₁ ⊤) (completedTrace η₂ ⊤) := by
  obtain ⟨-, -, hst, hmin⟩ := hF
  have hH₂ : η₂ t₀ ∈ H := hst ▸ hH
  obtain ⟨s, hs, hrun₁, hbefore₁, hpart₁⟩ := side h₁ h0₁ hH
  obtain ⟨t, ht, -, hbefore₂, hpart₂⟩ := side h₂ h0₂ hH₂
  refine ⟨s, t, hs, ht, ?_, ?_, ?_⟩
  · rw [hrun₁]
    exact ⟨_, hH, rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨v', hv', he⟩
    obtain ⟨σ, hσ, e1⟩ := hbefore₁ v hv
    obtain ⟨τ, hτ, e2⟩ := hbefore₂ v' hv'
    rw [e1, e2] at he
    have hc := hmin σ τ le_top le_top (OnePoint.coe_injective he).symm
    exact absurd hc.1 (not_le.2 hσ)
  · rw [hpart₁, hpart₂]
    obtain ⟨a, c, ha₀, -, hc₀, -, hac, e, he⟩ := hA
    have hboth : a = ⊤ ∧ c = ⊤ := by
      rcases hac with ha | hc
      · exact ⟨ha, top_of_iso e ha hc₀⟩
      · exact ⟨top_of_iso e.symm hc ha₀, hc⟩
    obtain ⟨rfl, rfl⟩ := hboth
    exact tails_eq h₁ e he

