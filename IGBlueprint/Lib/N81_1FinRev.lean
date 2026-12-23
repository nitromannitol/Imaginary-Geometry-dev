import IGBlueprint.S76LimitData
import IGBlueprint.Lib.N74_1Access
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N14_1RecordLimit

/-!
# Nodes 81.1 and 81.2: inversion with reversal of a proper curve

`invertedReverse A` is proper again, a lift of `A` gives a lift of `invertedReverse A` (the sign changes and the time is read
backwards), and the first visit of the radius `r` by the new curve is the last visit of the radius `r⁻¹` by `A`, and conversely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N81_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SphereTopology

local notation "I" => unitInterval

theorem cont (A : Curve) : Continuous A.run := N17_2Window.continuous_run A

/-- The path is constant on no interval. -/
def NC (F : ℝ → Sph) : Prop := ∀ a ∈ I, ∀ b ∈ I, a < b → ∃ t ∈ Icc a b, F t ≠ F a

theorem rep_nc {A : Curve} (h : A.start ≠ A.finish) : NC A.run := by
  intro a ha b hb hab
  obtain ⟨t, h1, h2, h3⟩ := N1_1.rep_ne_on_interval A (N1_1.Lc_pos_of_ne h) (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab
  refine ⟨t, ⟨h1, h2⟩, ?_⟩
  rw [N1_2.run_eq_rep, show a = ((⟨a, ha⟩ : I) : ℝ) from rfl, N1_2.run_eq_rep]
  exact h3

/-- **The clock of a path which is constant on no interval.** -/
theorem run_iso {F : ℝ → Sph} (hF : ContinuousOn F I) (h : NC F) : ∃ e : I ≃o I, ∀ t : I, (Curve.ofFun F).run (e t) = F t := by
  obtain ⟨p, hp, he⟩ : ∃ p : RawCurve, (∀ t : I, p t = F t) ∧ Curve.ofFun F = Curve.ofRaw p :=
    ⟨⟨fun t => F t, hF.comp_continuous continuous_subtype_val fun t => t.2⟩, fun _ => rfl,
      N17_2Chart.ofFun_eq fun _ => rfl⟩
  have hr : ∀ a b : I, a < b → ∃ t, a ≤ t ∧ t ≤ b ∧ p t ≠ p a := fun a b hab => by
    obtain ⟨t, ht, hne⟩ := h a a.2 b b.2 hab
    exact ⟨⟨t, a.2.1.trans ht.1, ht.2.trans b.2.2⟩, ht.1, ht.2, by rw [hp, hp]; exact hne⟩
  obtain ⟨t0, -, -, ht0⟩ := hr 0 1 zero_lt_one
  have hL : 0 < Curve.clock p 1 := N5_2.clock_pos_of_ne p ht0
  have hm : StrictMono (N4_3Rep.Phi p) := (N4_3Rep.Phi_mono p).strictMono_of_injective fun a b hab => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · obtain ⟨t, h1, h2, h3⟩ := hr a b hl
      exact h3 (N1_1.const_of_Phi_eq hL hl.le hab ⟨h1, h2⟩)
    · obtain ⟨t, h1, h2, h3⟩ := hr b a hl
      exact h3 (N1_1.const_of_Phi_eq hL hl.le hab.symm ⟨h1, h2⟩)
  refine ⟨hm.orderIsoOfSurjective _ (N4_3Rep.Phi_surj p hL), fun t => ?_⟩
  rw [he, ← hp]
  exact (N1_2.run_eq_rep _ _).trans (N1_1.rep_ofRaw_Phi hL t)

variable {A : Curve}

theorem start_ne_finish (hA : A ∈ properCurves) : A.start ≠ A.finish := by
  rw [hA.1, hA.2.1]
  exact fun e => OnePoint.infty_ne_coe _ e.symm

/-- **The inverted reversed curve in the clock of the curve.** -/
theorem run_inverted (h : A.start ≠ A.finish) :
    ∃ e : I ≃o I, ∀ t : I, (invertedReverse A).run (e t) = invert (A.run (1 - t)) := by
  have hinj : Function.Injective invert := Function.LeftInverse.injective (g := invert) invert_invert
  have cE : Continuous invert := continuous_invert
  have hB : invertedReverse A = (A.map invert).rev :=
    (N3_2.rev_map isCompact_univ (subset_univ _) cE.continuousOn).symm
  have nA := rep_nc h
  have n1 : NC (invert ∘ A.run) := fun a ha b hb hab => by
    obtain ⟨t, h1, h2⟩ := nA a ha b hb hab
    exact ⟨t, h1, fun e => h2 (hinj e)⟩
  obtain ⟨e₁, h1⟩ := run_iso (cE.comp (cont A)).continuousOn n1
  rw [hB]
  set c := A.map invert with hc
  have h1' : ∀ t : I, c.run (e₁ t) = invert (A.run t) := h1
  have e10 : e₁ 0 = 0 := e₁.map_bot
  have e11 : e₁ 1 = 1 := e₁.map_top
  have hce : c.start ≠ c.finish := fun e => by
    have h2 := h1' 0
    have h3 := h1' 1
    rw [e10] at h2
    rw [e11] at h3
    exact h (hinj (h2.symm.trans (e.trans h3)))
  have nc := rep_nc hce
  have n2 : NC fun s => c.run (1 + (0-1)*s) := fun a ha b hb hab => by
    by_contra hn
    push Not at hn
    obtain ⟨t, h2, h3⟩ := nc (1-b) ⟨by linarith [hb.2], by linarith [hb.1]⟩ (1-a)
      ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
    have h4 := hn (1-t) ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have h5 := hn b ⟨hab.le, le_rfl⟩
    refine h3 ?_
    rw [show 1 + (0-1)*(1-t) = t by ring] at h4
    rw [show 1 + (0-1)*b = 1-b by ring] at h5
    rw [h4, h5]
  obtain ⟨e₂, h2⟩ := run_iso (F := fun s => c.run (1 + (0-1)*s)) (by
    exact ((cont c).comp (by fun_prop)).continuousOn) n2
  have hm : StrictMono fun t : I => unitInterval.symm (e₁ (unitInterval.symm t)) := fun s t hst => by
    have h3 : unitInterval.symm t < unitInterval.symm s := unitInterval.symm_lt_symm.2 hst
    exact unitInterval.symm_lt_symm.2 (e₁.strictMono h3)
  have hs : Function.Surjective fun t : I => unitInterval.symm (e₁ (unitInterval.symm t)) := fun y =>
    ⟨unitInterval.symm (e₁.symm (unitInterval.symm y)), by simp⟩
  refine ⟨(hm.orderIsoOfSurjective _ hs).trans e₂, fun t => ?_⟩
  show (Curve.ofFun fun s => c.run (1 + (0-1)*s)).run (e₂ (unitInterval.symm (e₁ (unitInterval.symm t)))) = _
  rw [h2]
  have h3 : 1 + (0-1) * ((unitInterval.symm (e₁ (unitInterval.symm t)) : I) : ℝ) = (e₁ (unitInterval.symm t) : I) := by
    rw [unitInterval.coe_symm_eq]; ring
  rw [h3, h1', unitInterval.coe_symm_eq]

theorem order_mem_Ioo (e : I ≃o I) {t : I} (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) : (e t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have e0 : e 0 = 0 := e.map_bot
  have e1 : e 1 = 1 := e.map_top
  have h0 : (0 : I) < t := ht.1
  have h1 : t < (1 : I) := ht.2
  have a := e.strictMono h0
  have b := e.strictMono h1
  rw [e0] at a
  rw [e1] at b
  exact ⟨a, b⟩

theorem one_sub_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 1 - t ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- **A proper curve stays proper.** -/
theorem proper_inverted (hA : A ∈ properCurves) : invertedReverse A ∈ properCurves := by
  obtain ⟨e, he⟩ := run_inverted (start_ne_finish hA)
  have e0 : e 0 = 0 := e.map_bot
  have e1 : e 1 = 1 := e.map_top
  refine ⟨?_, ?_, ?_⟩
  · have h := he 0
    rw [e0] at h
    show (invertedReverse A).run ((0 : I) : ℝ) = pt 0
    rw [h, show (1 : ℝ) - ((0 : I) : ℝ) = 1 by simp, show A.run 1 = pole from hA.2.1, invert_pole]
  · have h := he 1
    rw [e1] at h
    show (invertedReverse A).run ((1 : I) : ℝ) = pole
    rw [h, show (1 : ℝ) - ((1 : I) : ℝ) = 0 by simp, show A.run 0 = pt 0 from hA.1, invert_pt_zero]
  · rw [disjoint_left]
    rintro y ⟨u, hu, rfl⟩ hy
    set t := e.symm ⟨u, Ioo_subset_Icc_self hu⟩ with ht
    have htu : (e t : ℝ) = u := by rw [ht, e.apply_symm_apply]
    have htI : (t : ℝ) ∈ Ioo (0 : ℝ) 1 := order_mem_Ioo e.symm (t := ⟨u, Ioo_subset_Icc_self hu⟩) hu
    rw [← htu, he t] at hy
    refine disjoint_left.1 hA.2.2 ⟨1 - t, one_sub_mem htI, rfl⟩ ?_
    rcases hy with hy | hy
    · right
      have := congrArg invert hy
      rwa [invert_invert, invert_pt_zero] at this
    · left
      have := congrArg invert (mem_singleton_iff.1 hy)
      rwa [invert_invert, invert_pole] at this

theorem invert_mem_radius {r : ℝ} (hr : 0 < r) (x : Sph) : invert x ∈ radiusSet r ↔ x ∈ radiusSet r⁻¹ := by
  have key : ∀ r : ℝ, 0 < r → ∀ y ∈ radiusSet r, invert y ∈ radiusSet r⁻¹ := by
    rintro r hr y ⟨z, hz, rfl⟩
    have hz' : ‖z‖ = r := hz
    have h0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz'
      exact hr.ne hz'
    rw [invert_pt_of_ne h0]
    exact ⟨z⁻¹, show ‖z⁻¹‖ = r⁻¹ by rw [norm_inv, hz'], rfl⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := key r hr _ h
    rwa [invert_invert] at this
  · have := key r⁻¹ (inv_pos.2 hr) x h
    rwa [inv_inv] at this

/-- **First and last visits are exchanged.** -/
theorem radius_times (hA : A ∈ properCurves) (e : I ≃o I)
    (he : ∀ t : I, (invertedReverse A).run (e t) = invert (A.run (1 - t))) {r : ℝ} (hr : 0 < r) :
    1 - (e.symm (projIcc 0 1 zero_le_one ((invertedReverse A).firstRadius r)) : ℝ) = A.lastRadius r⁻¹ ∧
    1 - (e.symm (projIcc 0 1 zero_le_one ((invertedReverse A).lastRadius r)) : ℝ) = A.firstRadius r⁻¹ := by
  set B := invertedReverse A with hBdef
  have hB : B ∈ properCurves := proper_inverted hA
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  -- a visit of `A` of the radius `r⁻¹` is a visit of `B` of the radius `r`, and conversely
  have toB : ∀ u : I, A.run u ∈ radiusSet r⁻¹ → B.run (e (unitInterval.symm u)) ∈ radiusSet r := by
    intro u hu
    rw [he, unitInterval.coe_symm_eq, show (1 : ℝ) - (1 - u) = u by ring]
    exact (invert_mem_radius hr _).2 hu
  have toA : ∀ v : I, B.run v ∈ radiusSet r → A.run (1 - (e.symm v : ℝ)) ∈ radiusSet r⁻¹ := by
    intro v hv
    have h := he (e.symm v)
    rw [e.apply_symm_apply] at h
    rw [h] at hv
    exact (invert_mem_radius hr _).1 hv
  have memI : ∀ v : I, 1 - (e.symm v : ℝ) ∈ unitInterval := fun v =>
    ⟨by linarith [(e.symm v).2.2], by linarith [(e.symm v).2.1]⟩
  have back : ∀ u v : I, (e (unitInterval.symm u) : ℝ) ≤ v → 1 - (e.symm v : ℝ) ≤ u := by
    intro u v h
    have h' : unitInterval.symm u ≤ e.symm v := by
      have := e.symm.monotone (show e (unitInterval.symm u) ≤ v from h)
      rwa [e.symm_apply_apply] at this
    have h'' : 1 - (u : ℝ) ≤ (e.symm v : ℝ) := by
      rw [← unitInterval.coe_symm_eq]; exact h'
    linarith
  have forth : ∀ u v : I, (v : ℝ) ≤ e (unitInterval.symm u) → (u : ℝ) ≤ 1 - (e.symm v : ℝ) := by
    intro u v h
    have h' : e.symm v ≤ unitInterval.symm u := by
      have := e.symm.monotone (show v ≤ e (unitInterval.symm u) from h)
      rwa [e.symm_apply_apply] at this
    have h'' : (e.symm v : ℝ) ≤ 1 - (u : ℝ) := by
      rw [← unitInterval.coe_symm_eq]; exact h'
    linarith
  constructor
  · obtain ⟨hv, hvr⟩ := N74_1Access.firstRadius_mem hB hr
    obtain ⟨hu, hur⟩ := N74_1Access.lastRadius_mem hA hr'
    set v : I := ⟨B.firstRadius r, Ioo_subset_Icc_self hv⟩ with hvdef
    set u : I := ⟨A.lastRadius r⁻¹, Ioo_subset_Icc_self hu⟩ with hudef
    rw [show projIcc 0 1 zero_le_one (B.firstRadius r) = v from projIcc_of_mem _ (Ioo_subset_Icc_self hv)]
    refine le_antisymm ?_ ?_
    · exact le_csSup ⟨1, fun t ht => ht.1.2⟩ ⟨memI v, toA v hvr⟩
    · refine forth u v ?_
      refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨(e (unitInterval.symm u)).2, toB u hur⟩)
      rintro t (rfl | ht)
      exacts [zero_le_one, ht.1.1]
  · obtain ⟨hv, hvr⟩ := N74_1Access.lastRadius_mem hB hr
    obtain ⟨hu, hur⟩ := N74_1Access.firstRadius_mem hA hr'
    set v : I := ⟨B.lastRadius r, Ioo_subset_Icc_self hv⟩ with hvdef
    set u : I := ⟨A.firstRadius r⁻¹, Ioo_subset_Icc_self hu⟩ with hudef
    rw [show projIcc 0 1 zero_le_one (B.lastRadius r) = v from projIcc_of_mem _ (Ioo_subset_Icc_self hv)]
    refine le_antisymm ?_ ?_
    · refine back u v ?_
      exact le_csSup ⟨1, fun t ht => ht.1.2⟩ ⟨(e (unitInterval.symm u)).2, toB u hur⟩
    · refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨memI v, toA v hvr⟩)
      rintro t (rfl | ht)
      exacts [zero_le_one, ht.1.1]

/-- **The lift of the inverted reversed curve.** It is minus the lift of the curve read backwards, and its values at the first
and last visits of `r` are those of the old lift at the last and first visits of `r⁻¹`. -/
theorem lift_inverted (hA : A ∈ properCurves) {θ : ℝ → ℝ} (hθ : A.argLift θ) :
    ∃ θ' : ℝ → ℝ, (invertedReverse A).argLift θ' ∧ ∀ r : ℝ, 0 < r →
      θ' ((invertedReverse A).firstRadius r) = -θ (A.lastRadius r⁻¹) ∧
      θ' ((invertedReverse A).lastRadius r) = -θ (A.firstRadius r⁻¹) := by
  obtain ⟨e, he⟩ := run_inverted (start_ne_finish hA)
  set g : ℝ → ℝ := fun s => 1 - (e.symm (projIcc 0 1 zero_le_one s) : ℝ) with hg
  have gc : Continuous g :=
    continuous_const.sub (continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc))
  have gm : ∀ s ∈ Ioo (0 : ℝ) 1, g s ∈ Ioo (0 : ℝ) 1 := by
    intro s hs
    have h : projIcc 0 1 zero_le_one s = (⟨s, Ioo_subset_Icc_self hs⟩ : I) := projIcc_of_mem _ _
    rw [hg]
    dsimp only
    rw [h]
    exact one_sub_mem (order_mem_Ioo e.symm (t := ⟨s, Ioo_subset_Icc_self hs⟩) hs)
  refine ⟨fun s => -θ (g s), ⟨(hθ.1.comp gc.continuousOn gm).neg, ?_⟩, fun r hr => ?_⟩
  · intro s hs
    set sI : I := ⟨s, Ioo_subset_Icc_self hs⟩ with hsI
    have hgs : g s = 1 - (e.symm sI : ℝ) := by
      rw [hg]
      dsimp only
      rw [show projIcc 0 1 zero_le_one s = sI from projIcc_of_mem _ (Ioo_subset_Icc_self hs)]
    have hrun : (invertedReverse A).run s = invert (A.run (g s)) := by
      have h := he (e.symm sI)
      rw [e.apply_symm_apply] at h
      rw [hgs]
      exact h
    obtain ⟨h1, h2, h3⟩ := hθ.2 (g s) (gm s hs)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h1
    have hz' : A.run (g s) = pt z := hz.symm
    have z0 : z ≠ 0 := fun h => h2 (by rw [hz', h])
    have hnew : (invertedReverse A).run s = pt z⁻¹ := by rw [hrun, hz', invert_pt_of_ne z0]
    refine ⟨?_, ?_, ?_⟩
    · rw [hnew]; exact OnePoint.coe_ne_infty _
    · rw [hnew]
      exact fun h => inv_ne_zero z0 (OnePoint.coe_injective h)
    · rw [hnew]
      rw [hz'] at h3
      change cis (θ (g s)) = z / (‖z‖ : ℂ) at h3
      change cis (-θ (g s)) = z⁻¹ / (‖z⁻¹‖ : ℂ)
      have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 z0).ne'
      have hinv : cis (-θ (g s)) = (cis (θ (g s)))⁻¹ := by
        unfold cis
        rw [← Complex.exp_neg]
        congr 1
        push_cast
        ring
      rw [hinv, h3, norm_inv, Complex.ofReal_inv]
      field_simp
  · obtain ⟨a, b⟩ := radius_times hA e he hr
    exact ⟨congrArg (fun t => -θ t) a, congrArg (fun t => -θ t) b⟩

/-- **Inversion with reversal is an involution.** -/
theorem invertedReverse_twice (A : Curve) : invertedReverse (invertedReverse A) = A := by
  have hi : Continuous invert := continuous_invert
  have ht : invert ∘ invert = id := funext invert_invert
  unfold invertedReverse
  rw [N3_2.rev_map isCompact_univ (subset_univ _) hi.continuousOn, N73_1Fin.map_map_univ _ hi hi, ht,
    N1_1.map_id, N14_1.rev_rev_curve]

end IGBlueprint.Lib.N81_1Fin
