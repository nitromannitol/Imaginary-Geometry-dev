import IGBlueprint.Lib.N79_1DlmFld
import IGBlueprint.Lib.N79_1DlmStg
import IGBlueprint.Lib.N79_1ConRootSide

/-!
# Node 79.1, a contact with line 1: the clock of an edge line on its stage

`stage_clock`: up to every time before its end a simple edge line of `J` is the path of its stage, read in the strip, in a strict clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Dlm

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N62_7Fin (exists_clocked)

theorem stage_clock {p : PairParameters} {J : AnnularCut} {c ε y : ℝ} {S : Set Sample} {X : Fld J.window} {a : Stage} {g : HField}
    (hst : EdgeStage p J true c ε y S X a g) (hL : (J.edgeLine p true c ε y X).Simple) {x₁ : ℝ} (hx₁ : x₁ ∈ Ioo (0 : ℝ) 1) :
    ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ m : ℝ → ℝ, ContinuousOn m (Icc 0 t₁) ∧ StrictMonoOn m (Icc 0 t₁) ∧ m 0 = 0 ∧ m t₁ = x₁ ∧
      ∀ t ∈ Icc 0 t₁, (J.edgeLine p true c ε y X).run (m t) = pt (toStrip y (value (a.path.run t))) ∧
        ‖value (a.path.run t) + ((-y : ℝ) : ℂ) + c‖ < ε := by
  have hG := hst.good.toStageGood
  have I0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set f : Sph → Sph := translate ((-y : ℝ) : ℂ) with hf
  have hfc : Continuous f := N5_2.continuous_translate _
  set B : Curve := a.path.map f with hB
  obtain ⟨κb, kb⟩ := exists_clocked (F := fun s => f (a.path.run s)) (hfc.comp (N17_2Window.continuous_run a.path)).continuousOn
  have brun : ∀ t ∈ Icc (0:ℝ) 1, B.run (κb t) = f (a.path.run t) := kb.run
  set K : Set Sph := pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε} with hK
  set T : ℝ := B.firstTime Kᶜ with hT
  have bdd : BddBelow (insert 1 {t ∈ unitInterval | B.run t ∈ Kᶜ}) := ⟨0, by
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.1⟩
  have T1 : T ≤ 1 := csInf_le bdd (mem_insert _ _)
  have T0 : 0 ≤ T := le_csInf ⟨1, mem_insert _ _⟩ (by
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.1)
  have before : ∀ x, 0 ≤ x → x < T → B.run x ∈ K := fun x h0 h1 => by
    by_contra hn
    exact absurd (csInf_le bdd (mem_insert_of_mem _ ⟨⟨h0, h1.le.trans T1⟩, hn⟩)) (not_le.2 h1)
  have Bc : Continuous B.run := N17_2Window.continuous_run B
  set R := J.rawLine p true c ε y X with hR
  have eR : R = B.part 0 T := hst.line
  have eR' : R = Curve.ofFun fun s => B.run (0 + (T - 0) * s) := eR
  obtain ⟨κr, kr⟩ := exists_clocked (F := fun s => B.run (0 + (T - 0) * s)) (Bc.comp (by fun_prop)).continuousOn
  have eL : J.edgeLine p true c ε y X = Curve.ofFun fun s => pt (-Complex.I * value (R.run s)) := rfl
  -- the line is not constant
  have Tpos : 0 < T := by
    refine lt_of_le_of_ne T0 fun h => ?_
    have h2 : ∀ u ∈ Icc (0:ℝ) 1, R.run u = B.run 0 := fun u hu => by
      obtain ⟨s, hs, e⟩ := kr.surj hu
      rw [← e, eR', kr.run s hs, ← h]; norm_num
    have hc : ContinuousOn (fun s => pt (-Complex.I * value (R.run s))) (Icc (0:ℝ) 1) :=
      (continuousOn_const (c := pt (-Complex.I * value (B.run 0)))).congr fun u hu => by rw [h2 u hu]
    obtain ⟨κ, k⟩ := exists_clocked hc
    have h3 : (J.edgeLine p true c ε y X).run 0 = (J.edgeLine p true c ε y X).run 1 := by
      have e0 := k.run 0 I0
      have e1 := k.run 1 I1
      rw [k.toClk.zero, ← eL, h2 0 I0] at e0
      rw [k.toClk.one, ← eL, h2 1 I1] at e1
      rw [e0, e1]
    exact zero_ne_one (hL I0 I1 h3)
  have Kfin : ∀ x ∈ Icc 0 T, B.run x ∈ pt '' closedBall (-(c:ℂ)) ε := by
    have hKs : K ⊆ pt '' closedBall (-(c:ℂ)) ε := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, by rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]; exact hz.2.le, rfl⟩
    have hcl : IsClosed (pt '' closedBall (-(c:ℂ)) ε) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    intro x hx
    have hx' : x ∈ closure (Ico 0 T) := by rw [closure_Ico Tpos.ne]; exact hx
    exact closure_minimal (s := B.run '' Ico 0 T) (by rintro _ ⟨u, hu, rfl⟩; exact hKs (before u hu.1 hu.2)) hcl
      (image_closure_subset_closure_image Bc (mem_image_of_mem _ hx'))
  have aff : ∀ s ∈ Icc (0:ℝ) 1, 0 + (T - 0) * s ∈ Icc 0 T := fun s hs => ⟨by
    have := mul_nonneg T0 hs.1; linarith, by have := mul_le_mul_of_nonneg_left hs.2 T0; linarith⟩
  have Rfin : ∀ u ∈ Icc (0:ℝ) 1, R.run u ∈ pt '' closedBall (-(c:ℂ)) ε := fun u hu => by
    obtain ⟨s, hs, e⟩ := kr.surj hu
    rw [← e, eR', kr.run s hs]
    exact Kfin _ (aff s hs)
  have Fc : ContinuousOn (fun s => pt (-Complex.I * value (R.run s))) (Icc (0:ℝ) 1) :=
    OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul
      ((Root79Line2.cont_value _).comp (N17_2Window.continuous_run R).continuousOn Rfin))
  obtain ⟨κe, ke⟩ := exists_clocked Fc
  -- the composed clock
  obtain ⟨tm, htm, etm⟩ := kb.surj (show T ∈ Icc (0:ℝ) 1 from ⟨T0, T1⟩)
  set m : ℝ → ℝ := fun t => κe (κr (κb t / T)) with hm
  have sub : Icc 0 tm ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl htm.2
  have dI : ∀ t ∈ Icc 0 tm, κb t / T ∈ Icc (0:ℝ) 1 := fun t ht =>
    ⟨div_nonneg (kb.maps (sub ht)).1 T0, (div_le_one Tpos).2 (etm ▸ kb.mono (sub ht) htm ht.2)⟩
  have mc : ContinuousOn m (Icc 0 tm) := ke.toClk.cont.comp (kr.toClk.cont.comp ((kb.toClk.cont.mono sub).div_const T) dI) fun t ht => kr.maps (dI t ht)
  have mm : MonotoneOn m (Icc 0 tm) := fun t ht u hu htu => ke.mono (kr.maps (dI t ht)) (kr.maps (dI u hu))
    (kr.mono (dI t ht) (dI u hu) (div_le_div_of_nonneg_right (kb.mono (sub ht) (sub hu) htu) T0))
  have m0 : m 0 = 0 := by simp only [hm, kb.toClk.zero, zero_div, kr.toClk.zero, ke.toClk.zero]
  have full : ∀ t, κb t = T → m t = 1 := fun t h => by simp only [hm, h, div_self Tpos.ne', kr.toClk.one, ke.toClk.one]
  have mrun : ∀ t ∈ Icc 0 tm, (J.edgeLine p true c ε y X).run (m t) = pt (-Complex.I * value (f (a.path.run t))) := fun t ht => by
    rw [eL]
    refine (ke.run _ (kr.maps (dI t ht))).trans ?_
    show pt (-Complex.I * value (R.run (κr (κb t / T)))) = _
    rw [eR', kr.run _ (dI t ht), ← brun t (sub ht)]
    congr 4
    field_simp; ring
  obtain ⟨t₁, ht₁, e₁⟩ := intermediate_value_Icc htm.1 mc (show x₁ ∈ Icc (m 0) (m tm) by rw [m0, full tm etm]; exact ⟨hx₁.1.le, hx₁.2.le⟩)
  have t₁0 : 0 < t₁ := lt_of_le_of_ne ht₁.1 fun h => hx₁.1.ne (by rw [← e₁, ← h, m0])
  have t₁m : t₁ < tm := lt_of_le_of_ne ht₁.2 fun h => hx₁.2.ne (by rw [← e₁, h, full tm etm])
  have t₁1 : t₁ < 1 := t₁m.trans_le htm.2
  have sub1 : Icc 0 t₁ ⊆ Icc 0 tm := Icc_subset_Icc le_rfl t₁m.le
  have fin : ∀ t ∈ Icc 0 t₁, ∃ z : ℂ, a.path.run t = pt z := fun t ht => by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hG.finite t ⟨ht.1, ht.2.trans_lt t₁1⟩)
    exact ⟨z, hz.symm⟩
  have val : ∀ t ∈ Icc 0 t₁, value (f (a.path.run t)) = value (a.path.run t) + ((-y : ℝ) : ℂ) := fun t ht => by
    obtain ⟨z, hz⟩ := fin t ht
    rw [hz]; rfl
  have run1 : ∀ t ∈ Icc 0 t₁, (J.edgeLine p true c ε y X).run (m t) = pt (toStrip y (value (a.path.run t))) := fun t ht => by
    rw [mrun t (sub1 ht), val t ht]; rfl
  have mi : InjOn m (Icc 0 t₁) := fun t ht u hu e => by
    have h1 := OnePoint.coe_injective ((run1 t ht).symm.trans ((congrArg _ e).trans (run1 u hu)))
    have h2 := toStrip_inj y h1
    obtain ⟨z, hz⟩ := fin t ht
    obtain ⟨z', hz'⟩ := fin u hu
    refine hG.inj ⟨ht.1, ht.2.trans_lt t₁1⟩ ⟨hu.1, hu.2.trans_lt t₁1⟩ ?_
    rw [hz, hz'] at h2 ⊢
    exact congrArg pt h2
  refine ⟨t₁, ⟨t₁0, t₁1⟩, m, mc.mono sub1, fun t ht u hu htu => lt_of_le_of_ne (mm (sub1 ht) (sub1 hu) htu.le) fun e => htu.ne (mi ht hu e), m0, e₁,
    fun t ht => ⟨run1 t ht, ?_⟩⟩
  have lt : κb t < T := by
    refine lt_of_le_of_ne (etm ▸ kb.mono (sub (sub1 ht)) htm (sub1 ht).2) fun e => ?_
    have h1 := mm (sub1 ht) (sub1 ⟨t₁0.le, le_rfl⟩) ht.2
    rw [full t e, e₁] at h1
    exact absurd h1 (not_le.2 hx₁.2)
  obtain ⟨ζ, hζ, e⟩ := before (κb t) (kb.maps (sub (sub1 ht))).1 lt
  rw [brun t (sub (sub1 ht))] at e
  rw [← val t ht, ← e]
  exact hζ.2

end IGBlueprint.Lib.N79_1Dlm
