import MoT.S09D2F
import MoT.Sk08g
import MoT.S09B2BG
import MoT.S09FC

/-!
# Piece 9e: the limit with the observed pin, thin case (`12-inward.tex` lines 88 to 101)

The gaps after `S₀` are a wedge with the pin `c` (8m), and stay one after `-b`. Every other gap closes
after the inward time `0`, so its component lies in the bounded domain `Φ_0(𝔻)`, of finite area `A`; after `-b` it has area at most `e^{-γb} A`,
which is below all cutoffs for large `b`. Then the lists of all gaps are the lists of the gaps after `S₀`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist)
open scoped NNReal ENNReal Real Classical

namespace MoT.S09D2

open Anc Anc6 Anc7 Anc8 Sk09

variable {γ w : ℝ}

/-! ## The fields of the components -/

/-- The field of a component when a constant is added to the ambient field. -/
theorem isField_shift {a : PlaneRay} {h : PlaneField} {g : SlitGap a} {f : HField} (H : g.IsField γ h f) (t : ℝ) :
    g.IsField γ (shift h t) (shift f t) := by
  obtain ⟨l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, rfl⟩ := H
  refine ⟨l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, ?_⟩
  have c1 : Conf (fun z => Complex.exp (Ψ z)) quantumStrip ⊤ := ⟨h7.diff.cexp, h7.inj, fun _ _ => trivial⟩
  unfold ofStrip
  rw [Anc8.chg_shift c1, Anc8.chg_shift Sk08.conf_log]

theorem image_log : Complex.log '' points hWin = points quantumStrip := by
  refine Subset.antisymm (image_subset_iff.2 Sk08.conf_log.maps) fun z hz => ?_
  rw [Sk08.mem_strip] at hz
  refine ⟨Complex.exp z, ?_, Complex.log_exp (by linarith [hz.1, Real.pi_pos]) hz.2.le⟩
  show 0 < (Complex.exp z).im
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)

/-- For a good ambient field the field of a component is good, and its area is that of the component. -/
theorem field_good (hγ : γ ∈ Ioo 0 2) {a : PlaneRay} {h : PlaneField} (G : Sk03.AreaGood γ (restrictField deletedPlane h)) {g : SlitGap a}
    {f : HField} (H : g.IsField γ h f) :
    Sk03.AreaGood γ f ∧ ∃ R, S08K4.IsImg a g.1.1 g.1.2 R ∧ qArea γ f univ = planeArea γ h R := by
  obtain ⟨l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, rfl⟩ := H
  have c1 := S08K4.conf_exp h7
  have g1 := (S03A4.area_chart hγ G c1).1
  rw [S03S2.chg_rest γ c1 le_top h] at g1
  have c2 := Sk08.conf_log
  refine ⟨(S03A4.area_chart hγ g1 c2).1, _, ⟨l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, rfl⟩, ?_⟩
  have e1 := S08K4.area_image hγ le_top G (c1.comp c2)
  have e2 : ofStrip γ (chg γ quantumStrip (fun z => Complex.exp (Ψ z)) h) = chg γ hWin ((fun z => Complex.exp (Ψ z)) ∘ Complex.log) h :=
    chg_comp γ (⟨c1.diff, c1.inj, fun _ _ => trivial⟩ : Conf _ quantumStrip ⊤) c2 h
  rw [e2, e1, image_comp, image_log]; rfl

/-- The order of the gaps. -/
theorem ord_gap (a : PlaneRay) : Ord (SlitGap.before (a := a)) := by
  refine ⟨fun g => lt_irrefl _, fun g g' g'' h1 h2 => lt_trans h2 h1, fun g g' => ?_⟩
  obtain ⟨⟨x, y⟩, h⟩ := g
  obtain ⟨⟨x', y'⟩, h'⟩ := g'
  rcases lt_trichotomy y y' with hy | hy | hy
  · exact Or.inr (Or.inr hy)
  · refine Or.inr (Or.inl (Subtype.ext ?_))
    subst hy
    rcases lt_trichotomy x x' with hx | hx | hx
    · exact absurd h'.left (h.free x' ⟨hx, h'.lt⟩)
    · exact congrArg (·, y) hx
    · exact absurd h.left (h'.free x ⟨hx, h.lt⟩)
  · exact Or.inl hy

theorem toSlit_inj {a : PlaneRay} : Function.Injective (RayGap.toSlit (a := a)) := fun x y h => by
  have e : x.toSlit.1 = y.toSlit.1 := congrArg Subtype.val h
  exact Subtype.ext e

/-! ## One sample -/

/-- **One sample.** `C` is the chain of the gaps after `S₀` for the field `h + c`. For large `b` the lists of all gaps for `h + c - b` are those of the
chain `C` with `-b` added to its members. -/
theorem lists_agree (hγ : γ ∈ Ioo 0 2) {a : PlaneRay} {h : PlaneField} {c : ℝ} {C : Chain (Bead γ)}
    (hln : IGBlueprint.Lib.N37_4Fin.Ln a) (hbd : Bornology.IsBounded (rayChart a 0 '' D))
    (hgood : ∀ t : ℝ, Sk03.AreaGood γ (restrictField deletedPlane (shift h t)))
    (hfin : ∀ r : ℝ, planeArea γ h (Metric.ball 0 r) < ⊤)
    (hex : ∀ g : SlitGap a, ∃ f, g.IsField γ h f)
    (hC : ∀ f : RayGap a → HField, (∀ g : RayGap a, g.toSlit.IsField γ (shift h c) (f g)) → IsChainOf RayGap.before (fun g => Bead.of γ (f g)) C)
    (hH : chainAll (BHas γ) C) {n : ℕ} {ε : Fin n → ℝ} (hε : ∀ i, 0 < ε i) :
    ∀ᶠ b in atTop, (fun i => slitBig γ (ε i) a (shift h (c - b))) = fun i => lst γ (ε i) (chainMap (shB γ (-b)) C) := by
  obtain ⟨r, hr⟩ := hbd.subset_ball 0
  set A := planeArea γ h (Metric.ball 0 r) with hA
  have scal : ∀ t B, planeArea γ (shift h t) B = ENNReal.ofReal (Real.exp (γ * t)) * planeArea γ h B := fun t B => by
    have e0 : shift h 0 = h := shift_zero h
    have g0 := hgood 0
    rw [e0] at g0
    unfold planeArea
    rw [S08K4.rest_shift le_top]
    exact (area_shift hγ g0 t B).2
  -- the late components are small
  have small : ∀ᶠ b : ℝ in atTop, ∀ i, ENNReal.ofReal (Real.exp (γ * (c - b))) * A < ENNReal.ofReal (ε i) := by
    refine eventually_all.2 fun i => ?_
    have h1 : Tendsto (fun b : ℝ => γ * (c - b)) atTop atBot :=
      Tendsto.const_mul_atBot hγ.1 (tendsto_atBot_add_const_left atTop c tendsto_neg_atTop_atBot)
    have h2 : Tendsto (fun b : ℝ => ENNReal.ofReal (Real.exp (γ * (c - b))) * A) atTop (𝓝 (0 * A)) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr (hfin r).ne)
      simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp h1)
    rw [zero_mul] at h2
    exact h2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (hε i)))
  filter_upwards [small] with b hb
  set h' := shift h (c - b) with hh'
  have hF : ∀ g : SlitGap a, g.IsField γ h' (gapField γ h' g) := fun g => by
    obtain ⟨f, hf⟩ := hex g
    exact Classical.epsilon_spec (p := g.IsField γ h') ⟨_, isField_shift hf (c - b)⟩
  let f : RayGap a → HField := fun g => shift (gapField γ h' g.toSlit) b
  have hf : ∀ g : RayGap a, g.toSlit.IsField γ (shift h c) (f g) := fun g => by
    have := isField_shift (hF g.toSlit) b
    rwa [hh', shift_shift, sub_add_cancel] at this
  have back : ∀ g : RayGap a, shift (f g) (-b) = gapField γ h' g.toSlit := fun g => by
    show shift (shift _ b) (-b) = _
    rw [shift_shift, add_neg_cancel, shift_zero]
  obtain ⟨⟨R, hR⟩, hall⟩ := hC f hf
  have hR' : ListsOf RayGap.before (fun g => Bead.of γ (f g)) R := hR
  have hCR := hall R hR
  have good1 : ∀ g, Sk03.AreaGood γ (gapField γ h' g) := fun g => (field_good hγ (hgood _) (hF g)).1
  have hhas : ∀ g : RayGap a, Has γ (gapField γ h' g.toSlit) := fun g => by
    rw [← back g]
    refine has_shift hγ (area_shift hγ (good1 g.toSlit) b univ).1 ?_ (-b)
    obtain ⟨e, h1, -⟩ := hR'
    rw [hCR] at hH
    have := (chainAll_mk _ _).1 hH (e.symm g)
    rw [h1, e.apply_symm_apply] at this
    exact this
  have hlist : ListsOf (fun g g' : RayGap a => g.toSlit.before g'.toSlit) (fun g : RayGap a => Bead.of γ (gapField γ h' g.toSlit)) (R.map (shB γ (-b))) := by
    have := lists_shift (t := -b) hR'
    simp only [back] at this
    exact this
  funext i
  rw [hCR, chainMap_mk]
  refine list_eq (ord_gap a) RayGap.toSlit toSlit_inj (fun g => rule_of_good hγ (good1 _)) hhas (fun g hg => ?_) hlist
  rcases le_or_gt g.1.2 0 with hle | hgt
  · exact ⟨⟨g.1, g.2.lt, g.2.left, g.2.right, g.2.free, hle⟩, rfl⟩
  · exfalso
    obtain ⟨-, R', hR1, e⟩ := field_good hγ (hgood _) (hF g)
    have hsub := hR1.sub hln hgt
    rw [neg_zero] at hsub
    rw [e] at hg
    refine lt_irrefl _ (hg.trans_le ((measure_mono (hsub.trans hr)).trans ?_))
    rw [scal]
    exact (hb i).le

/-! ## The theorem -/

/-- A smooth density in the disk. -/
theorem exists_density : ∃ ρ : Test dWin, ∫ z, ρ z = 1 := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 dWin.isOpen 0 (by show (0 : ℂ) ∈ points dWin; rw [S07I.pts]; exact Metric.mem_ball_self one_pos)
  let b : ContDiffBump (0 : ℂ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hs : tsupport (b.normed volume) ⊆ points dWin := by
    rw [b.tsupport_normed_eq]
    exact (Metric.closedBall_subset_ball (by show r / 2 < r; linarith)).trans hb
  refine ⟨⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, hs⟩, ?_⟩
  exact b.integral_normed

/-- **9e, the limit with the observed pin** (`12-inward.tex` lines 88 to 101). -/
theorem observed_pin : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → PlaneRay} {h : Ω → PlaneField} (E : InwardPair γ w P a h),
    ∃ c : Ω → ℝ, AEMeasurable c P ∧ ∀ (n : ℕ) (ε : Fin n → ℝ), (∀ i, 0 < ε i) →
      Tendsto (fun b : ℝ => QuantumZipper.TV.tvDist (P.map fun ω i => slitBig γ (ε i) (a ω) (shift (h ω) (c ω - b)))
        ((thinRaw γ w).map fun r i => rawBig γ (ε i) r)) atTop (𝓝 0) := by
  intro γ w hγ hw hw' Ω _ P a h E
  have hP : IsProbabilityMeasure P := E.field.prob
  have hk0 : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hk : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hT : IsProbabilityMeasure (thinRaw γ w) := by unfold thinRaw; infer_instance
  have hhm : AEMeasurable h P := by simpa using E.field.meas
  obtain ⟨ρ, hρ⟩ := exists_density
  let c : Ω → ℝ := fun ω => -(chg γ dWin (rayChart (a ω) 0) (h ω) ρ)
  have hc : AEMeasurable c P := by
    refine ((LQGMetric.measurable_distOn_apply ρ).comp_aemeasurable (S05M6.aemeasurable_chg γ hhm (S07I.ae_conf hγ.1 hw E 0) fun z hz => ?_)).neg
    obtain ⟨g, hg, he⟩ := S07I.known_chart hγ.1 hw E 0 hz
    exact ⟨g, hg.mono E.meas.comap_le le_rfl, he⟩
  refine ⟨c, hc, fun n ε hε => ?_⟩
  obtain ⟨C, hC, hC'⟩ := Sk08.n8m hγ hw hw' a h E ρ hρ
  have R := (MoT.S09F.gap_reads hγ hw hw').1 E
  have wed : wedge γ w = (thinRaw γ w).map (plainBeads γ) := by unfold wedge rawWedge; rw [ite_eq_right (not_le.2 hw')]
  -- almost surely
  have pull : ∀ {p : PlaneRay → Prop}, (∀ᵐ a ∂wpLaw (γ ^ 2) (w - 2) 0, p a) → ∀ᵐ ω ∂P, p (a ω) := fun hp =>
    ae_of_ae_map E.meas.aemeasurable (E.law ▸ hp)
  have hln := S08C.ae_ln (p := ⟨γ ^ 2, w - 2, 0⟩) ⟨hk0, by show -2 < w - 2; linarith⟩ hk
  rw [show Seed.rayLaw ⟨γ ^ 2, w - 2, 0⟩ = wpLaw (γ ^ 2) (w - 2) 0 by simp [Seed.rayLaw, Seed.μ]] at hln
  have hm : ContinuousOn (planeMean γ w) (points deletedPlane) := by
    refine continuousOn_const.mul fun z hz => (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 ?_)).continuousWithinAt
    rw [show points deletedPlane = ({0} : Set ℂ)ᶜ from isOpen_compl_singleton.interior_eq] at hz; exact hz
  have hl : LocallyIntegrableOn (planeMean γ w) (points (⊤ : Window)) :=
    (QuantumZipper.K3.locallyIntegrable_log_norm.smul (-(Q γ - w / (2 * γ)))).locallyIntegrableOn _
  have hall : ∀ᵐ ω ∂P, chainAll (BHas γ) (C ω) := by
    have hS := measurableSet_chainAll (measurableSet_bHas γ)
    refine ae_of_ae_map hC.1 ?_
    rw [hC.2, wed, ae_map_iff (measurable_plainBeads γ).aemeasurable hS]
    exact (MoT.S09B2B.beads_good hγ hw hw').1.mono fun r hr => all_has hr
  have agree : ∀ᵐ ω ∂P, ∀ᶠ b in atTop, (fun i => slitBig γ (ε i) (a ω) (shift (h ω) (c ω - b))) =
      fun i => lst γ (ε i) (chainMap (shB γ (-b)) (C ω)) := by
    filter_upwards [pull hln, pull (S08K.bounded_domains hk0 hk hw hw'), S08K4.good_given hγ .plane E.field hl le_top hm,
      (S08K.n8k2 hγ hw).2.1 Ω P a h E, R.chart, hC', hall] with ω h1 h2 h3 h4 h5 h6 h7
    refine lists_agree hγ h1 (h2 0) h3 (fun r => ?_) (fun g => ⟨_, (h5 g).1⟩) (fun f hf => h6.2 f hf) h7 hε
    have := (h4 0).2.1 r
    rwa [shift_zero] at this
  -- the two readings are measurable
  have mY : ∀ b : ℝ, AEMeasurable (fun ω (i : Fin n) => lst γ (ε i) (chainMap (shB γ (-b)) (C ω))) P := fun b =>
    aemeasurable_pi_iff.2 fun i => (measurable_lst γ (ε i)).comp_aemeasurable (law_shift hγ hw hC (-b)).1
  have mX : ∀ b : ℝ, AEMeasurable (fun ω (i : Fin n) => slitBig γ (ε i) (a ω) (shift (h ω) (c ω - b))) P := fun b => by
    refine aemeasurable_pi_iff.2 fun i => ?_
    obtain ⟨F, hF, hread⟩ := R.read (ε i) (hε i)
    have hs : AEMeasurable (fun ω => (a ω, shift (h ω) (c ω - b))) P :=
      E.meas.aemeasurable.prodMk (Lib.N25_2.measurable_shiftMap.comp_aemeasurable (hhm.prodMk (hc.sub_const b)))
    exact (hF.comp_aemeasurable hs).congr (hread.mono fun ω hω => (hω _).symm)
  -- the law of the second reading is that of the wedge
  have law : ∀ b : ℝ, P.map (fun ω (i : Fin n) => lst γ (ε i) (chainMap (shB γ (-b)) (C ω))) =
      (thinRaw γ w).map fun r (i : Fin n) => rawBig γ (ε i) r := fun b => by
    have hL : Measurable fun (K : Chain (Bead γ)) (i : Fin n) => lst γ (ε i) K := measurable_pi_iff.2 fun i => measurable_lst γ (ε i)
    have h1 := law_shift hγ hw hC (-b)
    have h2 := AEMeasurable.map_map_of_aemeasurable hL.aemeasurable h1.1
    rw [h1.2, wed, Measure.map_map hL (measurable_plainBeads γ)] at h2
    refine h2.symm.trans (Measure.map_congr ?_)
    filter_upwards [(MoT.S09B2B.beads_good hγ hw hw').1] with r hr
    exact funext fun i => (rawBig_eq hr (ε i)).symm
  have := tendsto_tv mX mY agree
  simpa only [law] using this

end MoT.S09D2
