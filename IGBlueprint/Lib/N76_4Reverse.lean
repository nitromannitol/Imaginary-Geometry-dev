import IGBlueprint.S73ChangesData
import IGBlueprint.Lib.N76_4Defs
import IGBlueprint.Lib.N36_2FinSyn
import IGBlueprint.Lib.N36_2FinLnk
import IGBlueprint.Lib.N27_1Q9
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N3_2

/-! Node 76.4: a diagonal weld of a bead sequence turns, under `z ↦ 1/z`, into a diagonal
weld of the reversed sequence. The statement is deterministic. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4
open IGBlueprint IGBlueprint.Lib

attribute [-instance] IGBlueprint.curveTopology

/-! ### The turned field -/

def reflectC (z : ℂ) : ℂ := π * Complex.I - z

theorem reflectC_reflectC (z : ℂ) : reflectC (reflectC z) = z := sub_sub_cancel _ _

theorem points_strip : points quantumStrip = stripArea :=
  IsOpen.interior_eq <| (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

theorem reflectC_mapsTo : MapsTo reflectC (points quantumStrip) (points quantumStrip) := by
  rw [points_strip]
  intro z hz
  have h : (reflectC z).im = π - z.im := by simp [reflectC]
  exact ⟨by rw [h]; linarith [hz.2], by rw [h]; linarith [hz.1]⟩

theorem stripShore_turn_left (g : Fld quantumStrip) :
    stripShore (stripShore g .left) .left = g := by
  have hd : DifferentiableOn ℂ reflectC (points quantumStrip) := by
    unfold reflectC; fun_prop
  have hi : InjOn reflectC (points quantumStrip) := fun a _ b _ h => by
    have := congrArg reflectC h
    rwa [reflectC_reflectC, reflectC_reflectC] at this
  have h := N4_6FieldCompose.pullAdd_comp (U := quantumStrip) (V := quantumStrip)
    (W := quantumStrip) (f := reflectC) (g := reflectC) (a := fun _ => 0) (b := fun _ => 0)
    hd hi reflectC_mapsTo continuousOn_const hd hi reflectC_mapsTo continuousOn_const g
  have hff : reflectC ∘ reflectC = fun z => z := funext reflectC_reflectC
  have h0 : (fun _ : ℂ => (0:ℝ) + 0) = fun _ => 0 := funext fun _ => add_zero 0
  rw [hff, h0, N27_1Q9.pull_id] at h
  exact h

theorem stripShore_turn (g : Fld quantumStrip) (s : Side) :
    stripShore (stripShore g .left) s = stripShore g s.opp := by
  cases s with
  | left => exact stripShore_turn_left g
  | right => rfl

theorem turnBead_length (B : QuantumBead) (γ : ℝ) (s : Side) :
    (turnBead B).length γ s = B.length γ s.opp := by
  show stripLengthLimit γ (stripShore (stripShore B.field .left) s) = _
  rw [stripShore_turn]
  rfl

/-! ### The reversed curve -/

/-- The reversed and inverted curve, in the clock of the curve. -/
theorem invertedReverse_run {A : Curve} (h : A.start ≠ A.finish) :
    ∃ e : unitInterval ≃o unitInterval, ∀ t : unitInterval,
      (invertedReverse A).run (e t) = invert (A.run (1 - t)) := by
  have hcont : Continuous A.run := N36_2Fin.cont A
  have nA := N36_2Fin.rep_nc h
  have n1 : N36_2Fin.NC fun s => A.run (1 + (0-1)*s) := fun a ha b hb hab => by
    by_contra hn
    push Not at hn
    obtain ⟨t, h2, h3⟩ := nA (1-b) ⟨by linarith [hb.2], by linarith [hb.1]⟩ (1-a)
      ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
    have h4 := hn (1-t) ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have h5 := hn b ⟨hab.le, le_rfl⟩
    refine h3 ?_
    rw [show 1 + (0-1)*(1-t) = t by ring] at h4
    rw [show 1 + (0-1)*b = 1-b by ring] at h5
    rw [h4, h5]
  obtain ⟨e₁, h1⟩ := N36_2Fin.run_iso (F := fun s => A.run (1 + (0-1)*s))
    (hcont.comp (by fun_prop)).continuousOn n1
  set c := A.rev with hc
  have h1' : ∀ t : unitInterval, c.run (e₁ t) = A.run (1 - t) := fun t => by
    have : c.run (e₁ t) = A.run (1 + (0-1)*(t:ℝ)) := h1 t
    rw [this]; congr 1; ring
  have hinj : Function.Injective invert := SphereTopology.invertHomeo.injective
  have hce : c.start ≠ c.finish := fun e => by
    have h2 := h1' 0
    have h3 := h1' 1
    rw [show e₁ 0 = 0 from map_bot e₁] at h2
    rw [show e₁ 1 = 1 from map_top e₁] at h3
    have h2' : c.start = A.finish := by
      refine Eq.trans h2 ?_
      show A.run (1 - 0) = A.run 1
      rw [sub_zero]
    have h3' : c.finish = A.start := by
      refine Eq.trans h3 ?_
      show A.run (1 - 1) = A.run 0
      rw [sub_self]
    exact h (h3'.symm.trans (e.symm.trans h2'))
  have nc := N36_2Fin.rep_nc hce
  have n2 : N36_2Fin.NC (invert ∘ c.run) := fun a ha b hb hab => by
    obtain ⟨t, h1, h2⟩ := nc a ha b hb hab
    exact ⟨t, h1, fun e => h2 (hinj e)⟩
  obtain ⟨e₂, h2⟩ := N36_2Fin.run_iso
    (SphereTopology.continuous_invert.comp (N36_2Fin.cont c)).continuousOn n2
  refine ⟨e₁.trans e₂, fun t => ?_⟩
  show (Curve.ofFun (invert ∘ c.run)).run (e₂ (e₁ t)) = _
  rw [h2]
  show invert (c.run (e₁ t)) = _
  rw [h1']

/-! ### The sphere maps -/

def negS : SphereMap := dilation (-1)

theorem negS_pt (z : ℂ) : negS (pt z) = pt (-z) := by
  show pt (((-1:ℝ):ℂ) * z) = pt (-z)
  rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]

theorem negS_eq (x : Sph) : negS x = exchange (invert x) := by
  show dilation (-1) x = dilation (-1) (invert (invert x))
  rw [SphereTopology.invert_invert]

theorem negS_continuous : Continuous negS := by
  rw [show negS = exchange ∘ invert from funext negS_eq]
  exact N17_2Rev.continuous_exchange.comp SphereTopology.continuous_invert

theorem negS_negS (x : Sph) : negS (negS x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show negS (negS (pt z)) = pt z
    rw [negS_pt, negS_pt, neg_neg]

def negHomeo : Sph ≃ₜ Sph where
  toFun := negS
  invFun := negS
  left_inv := negS_negS
  right_inv := negS_negS
  continuous_toFun := negS_continuous
  continuous_invFun := negS_continuous

def exchHomeo : Sph ≃ₜ Sph where
  toFun := exchange
  invFun := exchange
  left_inv := N3_2.exchange_exchange
  right_inv := N3_2.exchange_exchange
  continuous_toFun := N17_2Rev.continuous_exchange
  continuous_invFun := N17_2Rev.continuous_exchange

theorem value_negS (x : Sph) : value (negS x) = -value x := by
  induction x using OnePoint.rec with
  | infty =>
    show (0:ℂ) = -0
    rw [neg_zero]
  | coe z =>
    show value (negS (pt z)) = -value (pt z)
    rw [negS_pt]; rfl

theorem exchange_pt_ne {z : ℂ} (hz : z ≠ 0) : exchange (pt z) = pt (-z⁻¹) := by
  have h : invert (pt z) = pt z⁻¹ := by
    show (if z = 0 then pole else pt z⁻¹) = pt z⁻¹
    rw [if_neg hz]
  show negS (invert (pt z)) = _
  rw [h, negS_pt]

theorem exchange_pt_exp (w : ℂ) :
    exchange (pt (Complex.exp w)) = pt (Complex.exp (π * Complex.I - w)) := by
  rw [exchange_pt_ne (Complex.exp_ne_zero w), Complex.exp_sub, Complex.exp_pi_mul_I, neg_div,
    one_div]

theorem invert_pt_exp (w : ℂ) : invert (pt (Complex.exp w)) = pt (Complex.exp (-w)) := by
  show (if Complex.exp w = 0 then pole else pt (Complex.exp w)⁻¹) = _
  rw [if_neg (Complex.exp_ne_zero w), Complex.exp_neg]

theorem beadProjection_zero {A : Curve} (h : A.start = pt 0) (w : ℂ) :
    beadProjection A w = pt (Complex.exp w) := by
  have h' : A.start ≠ pole := by rw [h]; exact OnePoint.coe_ne_infty 0
  rw [beadProjection, if_neg h']

theorem stripChart_turn {F : SphereMap} {U : Set ℂ} {x y : ℂ}
    (hF : StripChart F (pt '' U) (pt x) (pt y)) :
    StripChart (negS ∘ F ∘ exchange) (pt '' ((fun z => -z) '' U)) (pt (-y)) (pt (-x)) := by
  obtain ⟨⟨⟨⟨hr, hrU, hbij, hcont, hdiff⟩, hcl⟩, h0, h1⟩, hinj⟩ := hF
  have hset : pt '' ((fun z => -z) '' U) = negS '' (pt '' U) := by
    rw [image_image, image_image]
    exact image_congr fun z _ => (negS_pt z).symm
  have hex : BijOn exchange half half := by
    refine ⟨N17_2Raw.mapsTo_exchange_half, exchHomeo.injective.injOn, fun w hw => ?_⟩
    exact ⟨exchange w, N17_2Raw.mapsTo_exchange_half hw, N3_2.exchange_exchange w⟩
  have hbij' : BijOn (negS ∘ F ∘ exchange) half (pt '' ((fun z => -z) '' U)) := by
    rw [hset]
    exact (negHomeo.injective.injOn.bijOn_image).comp (hbij.comp hex)
  have hcont' : ContinuousOn (negS ∘ F ∘ exchange) (closure half) :=
    negS_continuous.comp_continuousOn
      (hcl.comp N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange)
  have h00 : exchange (pt 0) = pole := by
    show negS (invert (pt 0)) = pole
    have : invert (pt 0) = pole := by
      show (if (0:ℂ) = 0 then pole else pt (0:ℂ)⁻¹) = pole
      rw [if_pos rfl]
    rw [this]; rfl
  have h11 : exchange pole = pt 0 := by
    rw [← h00, N3_2.exchange_exchange]
  refine ⟨⟨⟨⟨hr, ?_, hbij', hcont'.mono subset_closure, ?_⟩, hcont'⟩, ?_, ?_⟩, ?_⟩
  · rw [hset]
    exact ⟨negHomeo.isOpen_image.2 hrU.1, hrU.2.image _ negS_continuous.continuousOn⟩
  · intro z hz hne
    have hz0 : z ≠ 0 := by
      rintro rfl
      have := N17_2Raw.mapsTo_exchange_half hz
      rw [h00] at this
      obtain ⟨w, -, hw⟩ := this
      exact OnePoint.coe_ne_infty w hw
    have hz' : pt (-z⁻¹) ∈ half := by
      rw [← exchange_pt_ne hz0]; exact N17_2Raw.mapsTo_exchange_half hz
    have hne' : F (pt (-z⁻¹)) ≠ pole := fun e => hne (by
      show negS (F (exchange (pt z))) = pole
      rw [exchange_pt_ne hz0, e]; rfl)
    have hd := hdiff _ hz' hne'
    have hev : localCoord (negS ∘ F ∘ exchange) =ᶠ[𝓝 z] fun w => -(localCoord F (-w⁻¹)) := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      show value (negS (F (exchange (pt w)))) = -value (F (pt (-w⁻¹)))
      rw [exchange_pt_ne hw, value_negS]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact (hd.comp z ((differentiableAt_inv hz0).neg)).neg
  · show negS (F (exchange (pt 0))) = pt (-y)
    rw [h00, h1, negS_pt]
  · show negS (F (exchange pole)) = pt (-x)
    rw [h11, h0, negS_pt]
  · exact negHomeo.injective.comp_injOn
      (hinj.comp exchHomeo.injective.injOn N17_2Raw.mapsTo_exchange)

/-! ### An order isomorphism of the interval as a map of the line -/

def ext (e : unitInterval ≃o unitInterval) : ℝ → ℝ :=
  IccExtend zero_le_one fun x => (e x : ℝ)

theorem ext_of_mem (e : unitInterval ≃o unitInterval) {x : ℝ} (hx : x ∈ unitInterval) :
    ext e x = e ⟨x, hx⟩ := IccExtend_of_mem _ _ hx

theorem ext_mem (e : unitInterval ≃o unitInterval) (x : ℝ) : ext e x ∈ unitInterval :=
  (e (projIcc 0 1 zero_le_one x)).2

theorem ext_continuous (e : unitInterval ≃o unitInterval) : Continuous (ext e) :=
  (continuous_subtype_val.comp e.continuous).Icc_extend'

theorem ext_strict (e : unitInterval ≃o unitInterval) : StrictMonoOn (ext e) unitInterval := by
  intro x hx y hy h
  rw [ext_of_mem e hx, ext_of_mem e hy]
  exact e.strictMono (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) h

theorem ext_symm (e : unitInterval ≃o unitInterval) {x : ℝ} (hx : x ∈ unitInterval) :
    ext e.symm (ext e x) = x := by
  rw [ext_of_mem e hx, ext_of_mem e.symm (e ⟨x, hx⟩).2]
  simp

theorem ext_symm' (e : unitInterval ≃o unitInterval) {x : ℝ} (hx : x ∈ unitInterval) :
    ext e (ext e.symm x) = x := ext_symm e.symm hx

theorem ext_zero (e : unitInterval ≃o unitInterval) : ext e 0 = 0 := by
  rw [ext_of_mem e (left_mem_Icc.2 zero_le_one)]
  exact congrArg Subtype.val (show e 0 = 0 from map_bot e)

theorem ext_one (e : unitInterval ≃o unitInterval) : ext e 1 = 1 := by
  rw [ext_of_mem e (right_mem_Icc.2 zero_le_one)]
  exact congrArg Subtype.val (show e 1 = 1 from map_top e)

theorem ext_ioo (e : unitInterval ≃o unitInterval) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    ext e x ∈ Ioo (0:ℝ) 1 := by
  have h0 := ext_strict e (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hx) hx.1
  have h1 := ext_strict e (Ioo_subset_Icc_self hx) (right_mem_Icc.2 zero_le_one) hx.2
  rw [ext_zero] at h0
  rw [ext_one] at h1
  exact ⟨h0, h1⟩

theorem ext_between (e : unitInterval ≃o unitInterval) {c d t : ℝ} (hc : c ∈ unitInterval)
    (hd : d ∈ unitInterval) (ht : t ∈ Ioo (ext e c) (ext e d)) :
    t ∈ unitInterval ∧ ext e.symm t ∈ Ioo c d := by
  have htI : t ∈ unitInterval :=
    ⟨(ext_mem e c).1.trans ht.1.le, ht.2.le.trans (ext_mem e d).2⟩
  refine ⟨htI, ?_, ?_⟩
  · have := ext_strict e.symm (ext_mem e c) htI ht.1
    rwa [ext_symm e hc] at this
  · have := ext_strict e.symm htI (ext_mem e d) ht.2
    rwa [ext_symm e hd] at this

/-! ### One bead -/

def revBead (e : unitInterval ≃o unitInterval) (B : QuantumBead) : QuantumBead where
  openDisk := invert '' B.openDisk
  strip := invert ∘ B.strip ∘ atInfinity reflectC
  field := stripShore B.field .left
  bank s y := ext e (1 - B.bank s.opp y)

theorem revBead_length (e : unitInterval ≃o unitInterval) (B : QuantumBead) (γ : ℝ) (s : Side) :
    (revBead e B).length γ s = B.length γ s.opp :=
  turnBead_length B γ s

theorem geometry_bank {B : QuantumBead} {A : Curve} (h : B.geometry A) (s : Side) :
    Continuous (B.bank s) ∧ ∀ y, B.bank s y ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨-, p, a, b, U, F, -, -, -, hab, h'⟩ := h
  obtain ⟨-, -, -, -, -, -, -, hshore⟩ := h'
  obtain ⟨u, huc, -, hur, hub, -⟩ := hshore s
  have hfun : B.bank s = fun y => u (if s = .left then -y else y) := funext hub
  refine ⟨?_, fun y => ?_⟩
  · rw [hfun]
    split
    · exact huc.comp continuous_neg
    · exact huc
  · have hm : B.bank s y ∈ Ioo (a s) (b s) := by
      rw [hub, ← hur]; exact mem_range_self _
    exact ⟨(hab s).1.trans hm.1, hm.2.trans (hab s).2.2⟩

theorem revBead_geometry {A : Curve} (hs : A.start = pt 0) (hf : A.finish = pole)
    (e : unitInterval ≃o unitInterval)
    (he : ∀ t : unitInterval, (invertedReverse A).run (e t) = invert (A.run (1 - t)))
    (hs' : (invertedReverse A).start = pt 0) (hf' : (invertedReverse A).finish = pole)
    {B : QuantumBead} (h : B.geometry A) : (revBead e B).geometry (invertedReverse A) := by
  have htrace : (invertedReverse A).traceᶜ = SphereTopology.invertHomeo '' A.traceᶜ := by
    rw [image_compl_eq SphereTopology.invertHomeo.bijective]
    congr 1
    apply Subset.antisymm
    · rintro x ⟨t, ht, rfl⟩
      have h1 := he (e.symm ⟨t, ht⟩)
      rw [e.apply_symm_apply] at h1
      refine ⟨A.run (1 - (e.symm ⟨t, ht⟩ : ℝ)), ⟨_, ?_, rfl⟩, h1.symm⟩
      have := (e.symm ⟨t, ht⟩).2
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    · rintro x ⟨y, ⟨t, ht, rfl⟩, rfl⟩
      have h1t : 1 - t ∈ unitInterval := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨e ⟨1 - t, h1t⟩, (e _).2, ?_⟩
      rw [he]
      show invert (A.run (1 - (1 - t))) = invert (A.run t)
      rw [sub_sub_cancel]
  obtain ⟨-, p, a, b, U, F, hpc, hpi, hpA, hab, h'⟩ := h
  obtain ⟨he1, he2, hdisj, hF, hbij, hcomp, hstrip, hshore⟩ := h'
  choose u huc hum hur hub huF using hshore
  have hopp : ∀ s : Side, s.opp.opp = s := fun s => by cases s <;> rfl
  have h1a : ∀ s, 1 - a s ∈ unitInterval := fun s =>
    ⟨by linarith [(hab s).2.1, (hab s).2.2], by linarith [(hab s).1]⟩
  have h1b : ∀ s, 1 - b s ∈ unitInterval := fun s =>
    ⟨by linarith [(hab s).2.2], by linarith [(hab s).1, (hab s).2.1]⟩
  have haI : ∀ s, a s ∈ unitInterval := fun s =>
    ⟨(hab s).1.le, ((hab s).2.1.trans (hab s).2.2).le⟩
  have hbI : ∀ s, b s ∈ unitInterval := fun s =>
    ⟨((hab s).1.trans (hab s).2.1).le, (hab s).2.2.le⟩
  set g : ℝ → ℝ := fun t => 1 - ext e.symm t with hg
  set p' : ℝ → ℂ := fun t => -(p (g t)) - fullTurn * Complex.I with hp'
  set a' : Side → ℝ := fun s => ext e (1 - b s.opp) with ha'
  set b' : Side → ℝ := fun s => ext e (1 - a s.opp) with hb'
  have hg01 : MapsTo g (Ioo (0:ℝ) 1) (Ioo 0 1) := fun t ht => by
    have := ext_ioo e.symm ht
    exact ⟨sub_pos.2 this.2, sub_lt_self 1 this.1⟩
  have hgi : InjOn g (Ioo (0:ℝ) 1) := fun x hx y hy hxy => by
    have h2 : ext e.symm x = ext e.symm y := sub_right_injective hxy
    exact (ext_strict e.symm).injOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) h2
  have hgc : Continuous g := continuous_const.sub (ext_continuous _)
  have hwall : ∀ s t, beadWall p' s t = -(beadWall p s.opp (g t)) := by
    intro s t
    cases s
    · show p' t + fullTurn * Complex.I = -(p (g t))
      rw [hp']; ring
    · show p' t = -(p (g t) + fullTurn * Complex.I)
      rw [hp']; ring
  have hga : ∀ s, g (a' s) = b s.opp := fun s => by
    show 1 - ext e.symm (ext e (1 - b s.opp)) = b s.opp
    rw [ext_symm e (h1b _), sub_sub_cancel]
  have hgb : ∀ s, g (b' s) = a s.opp := fun s => by
    show 1 - ext e.symm (ext e (1 - a s.opp)) = a s.opp
    rw [ext_symm e (h1a _), sub_sub_cancel]
  have hbetween : ∀ s, MapsTo g (Ioo (a' s) (b' s)) (Ioo (a s.opp) (b s.opp)) := fun s t ht => by
    have := (ext_between e (h1b s.opp) (h1a s.opp) ht).2
    exact ⟨by show a s.opp < 1 - ext e.symm t; linarith [this.2],
      by show 1 - ext e.symm t < b s.opp; linarith [this.1]⟩
  have hab' : ∀ s, 0 < a' s ∧ a' s < b' s ∧ b' s < 1 := by
    intro s
    have h1 : 1 - b s.opp ∈ Ioo (0:ℝ) 1 :=
      ⟨by linarith [(hab s.opp).2.2], by linarith [(hab s.opp).1, (hab s.opp).2.1]⟩
    have h2 : 1 - a s.opp ∈ Ioo (0:ℝ) 1 :=
      ⟨by linarith [(hab s.opp).2.1, (hab s.opp).2.2], by linarith [(hab s.opp).1]⟩
    exact ⟨(ext_ioo e h1).1,
      ext_strict e (h1b _) (h1a _) (by linarith [(hab s.opp).2.1]), (ext_ioo e h2).2⟩
  have henter : beadWall p' .right (a' .right) = -(beadWall p .right (b .right)) := by
    rw [hwall, hga]
    show -(beadWall p .left (b .left)) = _
    rw [← he2]
  have hleave : beadWall p' .right (b' .right) = -(beadWall p .right (a .right)) := by
    rw [hwall, hgb]
    show -(beadWall p .left (a .left)) = _
    rw [← he1]
  have henter' : beadWall p' .right (a' .right) = beadWall p' .left (a' .left) := by
    rw [henter, hwall, hga]; rfl
  have hleave' : beadWall p' .right (b' .right) = beadWall p' .left (b' .left) := by
    rw [hleave, hwall, hgb]; rfl
  have hproj : ∀ w : ℂ, beadProjection (invertedReverse A) (-w) = invert (beadProjection A w) := by
    intro w
    rw [beadProjection_zero hs', beadProjection_zero hs, invert_pt_exp]
  refine ⟨Or.inl ⟨hs', hf'⟩, p', a', b', (fun z => -z) '' U, negS ∘ F ∘ exchange,
    ?_, ?_, ?_, hab', henter', hleave', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hpc.comp hgc.continuousOn hg01).neg).sub continuousOn_const
  · intro x hx y hy hxy
    have h2 : p (g x) = p (g y) := neg_injective (sub_left_injective hxy)
    exact hgi hx hy (hpi (hg01 hx) (hg01 hy) h2)
  · intro t ht
    have htI := Ioo_subset_Icc_self ht
    have h1 := he (e.symm ⟨t, htI⟩)
    rw [e.apply_symm_apply] at h1
    have h2 : g t = 1 - (e.symm ⟨t, htI⟩ : ℝ) := by
      show 1 - ext e.symm t = _
      rw [ext_of_mem e.symm htI]
    rw [h1, ← h2, ← hpA _ (hg01 ht), ← hproj]
    have h3 : (fullTurn:ℂ) * Complex.I = 2 * π * Complex.I := by
      unfold fullTurn; push_cast; ring
    rw [beadProjection_zero hs', beadProjection_zero hs', hp']
    show pt (Complex.exp (-(p (g t)) - fullTurn * Complex.I)) = _
    rw [h3, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  · intro s
    rw [Set.disjoint_left]
    rintro z ⟨t, ht, rfl⟩ ⟨t', ht', hz⟩
    rw [hwall, hwall, neg_inj] at hz
    exact Set.disjoint_left.1 (hdisj s.opp) (mem_image_of_mem _ (hbetween s ht))
      ⟨g t', hg01 ht', hz⟩
  · rw [henter, hleave]
    exact stripChart_turn hF
  · show BijOn (beadProjection (invertedReverse A)) _ (invert '' B.openDisk)
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [hproj]
      exact mem_image_of_mem _ (hbij.mapsTo hw)
    · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
      rw [hproj, hproj] at h
      rw [hbij.injOn hw hw' (SphereTopology.invertHomeo.injective h)]
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hbij.surjOn hx
      exact ⟨-w, mem_image_of_mem _ hw, hproj w⟩
  · show invert '' B.openDisk ∈ componentsOf (invertedReverse A).traceᶜ
    rw [htrace]
    exact SphereTopology.isComp_image SphereTopology.invertHomeo hcomp
  · intro z hz
    have hz' : reflectC z ∈ closure stripArea := by
      have hm : MapsTo reflectC stripArea stripArea := by
        rw [← points_strip]; exact reflectC_mapsTo
      exact hm.closure (by unfold reflectC; fun_prop) hz
    show invert (B.strip (pt (reflectC z))) = _
    rw [hstrip _ hz', ← hproj]
    show _ = beadProjection (invertedReverse A)
      (value (negS (F (exchange (pt (Complex.exp z))))))
    rw [exchange_pt_exp, value_negS]
    rfl
  · intro s
    refine ⟨fun x => ext e (1 - u s.opp (-x)), ?_, ?_, ?_, ?_, ?_⟩
    · exact (ext_continuous e).comp (continuous_const.sub ((huc _).comp continuous_neg))
    · have hmem : ∀ x, 1 - u s.opp x ∈ unitInterval := fun x => by
        have : u s.opp x ∈ Ioo (a s.opp) (b s.opp) := by rw [← hur]; exact mem_range_self _
        exact ⟨by linarith [this.2, (hab s.opp).2.2], by linarith [this.1, (hab s.opp).1]⟩
      intro x y hxy
      exact ext_strict e (hmem _) (hmem _)
        (sub_lt_sub_left (hum s.opp (neg_lt_neg hxy)) 1)
    · have hmem : ∀ x, u s.opp x ∈ Ioo (a s.opp) (b s.opp) := fun x => by
        rw [← hur]; exact mem_range_self _
      apply Subset.antisymm
      · rintro _ ⟨x, rfl⟩
        have := hmem (-x)
        exact ⟨ext_strict e (h1b _) ⟨by linarith [this.2, (hab s.opp).2.2],
            by linarith [this.1, (hab s.opp).1]⟩ (sub_lt_sub_left this.2 1),
          ext_strict e ⟨by linarith [this.2, (hab s.opp).2.2],
            by linarith [this.1, (hab s.opp).1]⟩ (h1a _) (sub_lt_sub_left this.1 1)⟩
      · intro t ht
        obtain ⟨htI, h2⟩ := ext_between e (h1b s.opp) (h1a s.opp) ht
        have h3 : 1 - ext e.symm t ∈ range (u s.opp) := by
          rw [hur]; exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
        obtain ⟨x, hx⟩ := h3
        refine ⟨-x, ?_⟩
        show ext e (1 - u s.opp (- -x)) = t
        rw [neg_neg, hx, sub_sub_cancel, ext_symm' e htI]
    · intro y
      show ext e (1 - B.bank s.opp y) = ext e (1 - u s.opp (-(if s = .left then -y else y)))
      rw [hub]
      cases s <;> simp [Side.opp]
    · intro x
      have h1 : exchange (pt (Complex.exp ((x:ℂ) + (if s = .left then π else 0)*Complex.I)))
          = pt (Complex.exp (((-x : ℝ):ℂ) + (if s.opp = .left then π else 0)*Complex.I)) := by
        rw [exchange_pt_exp]
        congr 2
        cases s <;> simp [Side.opp] <;> ring
      show negS (F (exchange _)) = _
      rw [h1, huF, negS_pt, hwall]
      have h2 : g (ext e (1 - u s.opp (-x))) = u s.opp (-x) := by
        have : u s.opp (-x) ∈ Ioo (a s.opp) (b s.opp) := by rw [← hur]; exact mem_range_self _
        show 1 - ext e.symm (ext e (1 - u s.opp (-x))) = _
        rw [ext_symm e ⟨by linarith [this.2, (hab s.opp).2.2],
          by linarith [this.1, (hab s.opp).1]⟩, sub_sub_cancel]
      rw [h2]

/-! ### The shore measure -/

theorem measure_single_zero {m : Measure ℝ} [IsFiniteMeasure m] {c : ℝ → ℝ}
    (hc : ∀ t, c t = (m (Icc 0 t)).toReal) (hcont : ContinuousOn c unitInterval)
    (h0 : c 0 = 0) {t : ℝ} (ht : t ∈ unitInterval) : m {t} = 0 := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h
    rw [hc, Icc_self] at h0
    exact (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (measure_ne_top m _)
  · set s : ℕ → ℝ := fun k => t - t / (k+2) with hs
    have hsI : ∀ k, s k ∈ unitInterval ∧ s k < t := fun k => by
      have h1 : 0 < t / ((k:ℝ)+2) := by positivity
      have h2 : t / ((k:ℝ)+2) ≤ t := div_le_self h.le (by
        have : (0:ℝ) ≤ k := Nat.cast_nonneg k
        linarith)
      exact ⟨⟨by simp only [hs]; linarith, by simp only [hs]; linarith [ht.2]⟩,
        by simp only [hs]; linarith⟩
    have hmono : Monotone s := fun i j hij => by
      have : (i:ℝ) ≤ j := Nat.cast_le.2 hij
      have : t / ((j:ℝ)+2) ≤ t / ((i:ℝ)+2) :=
        div_le_div_of_nonneg_left h.le (by positivity) (by linarith)
      simp only [hs]; linarith
    have hlim : Tendsto s atTop (𝓝 t) := by
      have h1 : Tendsto (fun k : ℕ => (k:ℝ)+2) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have h2 := (tendsto_const_nhds (x := t)).sub (h1.const_div_atTop t)
      rwa [sub_zero] at h2
    have hU : ⋃ k, Icc 0 (s k) = Ico 0 t := by
      apply Subset.antisymm
      · exact iUnion_subset fun k x hx => ⟨hx.1, hx.2.trans_lt (hsI k).2⟩
      · intro x hx
        obtain ⟨k, hk⟩ := (hlim.eventually (lt_mem_nhds hx.2)).exists
        exact mem_iUnion.2 ⟨k, hx.1, hk.le⟩
    have h3 : Tendsto (fun k => m (Icc 0 (s k))) atTop (𝓝 (m (Ico 0 t))) := by
      rw [← hU]
      exact tendsto_measure_iUnion_atTop fun i j hij => Icc_subset_Icc_right (hmono hij)
    have h4 : Tendsto (fun k => c (s k)) atTop (𝓝 (c t)) :=
      (hcont t ht).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun k => (hsI k).1⟩)
    have h5 : c t = (m (Ico 0 t)).toReal := by
      refine tendsto_nhds_unique h4 ?_
      rw [show (fun k => c (s k)) = fun k => (m (Icc 0 (s k))).toReal from funext fun k => hc _]
      exact (ENNReal.tendsto_toReal (measure_ne_top m _)).comp h3
    rw [hc, ENNReal.toReal_eq_toReal_iff' (measure_ne_top m _) (measure_ne_top m _),
      ← Ico_union_right h.le, measure_union (by simp) (measurableSet_singleton t)] at h5
    exact (ENNReal.add_right_inj (measure_ne_top m (Ico 0 t))).1 (by rw [h5, add_zero])

/-- The clock of the pushed shore measure. -/
theorem clock_reverse {m : Measure ℝ} [IsFiniteMeasure m] {c : ℝ → ℝ} {ℓ : ℝ}
    (hc : ∀ t, c t = (m (Icc 0 t)).toReal) (hcont : ContinuousOn c unitInterval)
    (h0 : c 0 = 0) (h1 : c 1 = ℓ) (huniv : (m univ).toReal = ℓ)
    (e : unitInterval ≃o unitInterval) {τ : ℝ} (hτ : τ ∈ unitInterval) :
    (m.map (fun x => ext e (1 - x)) (Icc 0 τ)).toReal = ℓ - c (1 - ext e.symm τ) := by
  have hφ : Measurable fun x => ext e (1 - x) :=
    ((ext_continuous e).comp (continuous_const.sub continuous_id)).measurable
  have hIuniv : m unitInterval = m univ := by
    refine le_antisymm (measure_mono (subset_univ _)) ?_
    have h2 : (m univ).toReal ≤ (m unitInterval).toReal := by
      rw [huniv, ← h1, hc]
    exact (ENNReal.toReal_le_toReal (measure_ne_top m _) (measure_ne_top m _)).1 h2
  have hnull : ∀ᵐ x ∂m, x ∈ unitInterval :=
    mem_ae_iff.2 ((measure_compl measurableSet_Icc (measure_ne_top m _)).trans
      (by rw [hIuniv, tsub_self]))
  set w := ext e.symm τ with hw
  have hwI : w ∈ unitInterval := ext_mem _ _
  have h1w : 1 - w ∈ unitInterval := ⟨by linarith [hwI.2], by linarith [hwI.1]⟩
  rw [Measure.map_apply hφ measurableSet_Icc]
  have hset : (fun x => ext e (1 - x)) ⁻¹' Icc 0 τ =ᵐ[m] Icc (1 - w) 1 := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [hnull] with x hx
    have h1x : 1 - x ∈ unitInterval := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have key : ext e (1 - x) ≤ τ ↔ 1 - x ≤ w := by
      rw [← (ext_strict e).le_iff_le h1x hwI, hw, ext_symm' e hτ]
    constructor
    · intro h
      exact ⟨by linarith [key.1 h.2], hx.2⟩
    · intro h
      exact ⟨(ext_mem e _).1, key.2 (by linarith [h.1])⟩
  rw [measure_congr hset]
  have hsplit : m (Icc 0 1) = m (Ico 0 (1 - w)) + m (Icc (1 - w) 1) := by
    rw [← Ico_union_Icc_eq_Icc h1w.1 h1w.2, measure_union _ measurableSet_Icc]
    exact Set.disjoint_left.2 fun x hx hx' => absurd hx'.1 (not_le.2 hx.2)
  have hat : m (Ico 0 (1 - w)) = m (Icc 0 (1 - w)) := by
    have h2 := measure_single_zero hc hcont h0 h1w
    refine le_antisymm (measure_mono Ico_subset_Icc_self) ?_
    rw [← Ico_union_right h1w.1]
    exact (measure_union_le _ _).trans_eq (by rw [h2, add_zero])
  have h3 := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add (measure_ne_top m _) (measure_ne_top m _), hat, ← hc 1, h1, ← hc (1 - w)] at h3
  linarith

/-! ### The seam relation -/

theorem eqvGen_flip {R R' : ℝ → ℝ → Prop} {ℓ : ℝ}
    (h : ∀ a b, R' a b ↔ R (ℓ - b) (ℓ - a)) (x y : ℝ) :
    Relation.EqvGen R' (ℓ - x) (ℓ - y) ↔ Relation.EqvGen R x y := by
  constructor
  · intro hxy
    have key : ∀ a b, Relation.EqvGen R' a b → Relation.EqvGen R (ℓ - a) (ℓ - b) := by
      intro a b hab
      induction hab with
      | rel a b hab => exact .symm _ _ (.rel _ _ ((h a b).1 hab))
      | refl a => exact .refl _
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'
    have := key _ _ hxy
    rwa [sub_sub_cancel, sub_sub_cancel] at this
  · intro hxy
    induction hxy with
    | rel a b hab =>
      refine .symm _ _ (.rel _ _ ((h _ _).2 ?_))
      rwa [sub_sub_cancel, sub_sub_cancel]
    | refl a => exact .refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'

theorem sideMass_union (γ : ℝ) (D : BeadSequence) (s : Side) {A B : Set ℝ} (h : Disjoint A B) :
    sideMass γ D s (A ∪ B) = sideMass γ D s A + sideMass γ D s B := by
  unfold sideMass
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  by_cases hA : (D n).1 ∈ A
  · have hB : (D n).1 ∉ B := Set.disjoint_left.1 h hA
    simp [hA, hB]
  · by_cases hB : (D n).1 ∈ B <;> simp [hA, hB]

theorem sideMass_rev (γ T : ℝ) (D : BeadSequence) (s : Side) {A B : Set ℝ}
    (h : ∀ x, T - x ∈ A ↔ x ∈ B) :
    sideMass γ (revBeads T D) s A = sideMass γ D s.opp B := by
  refine tsum_congr fun n => ?_
  show (if T - (D n).1 ∈ A then (turnBead (D n).2).length γ s univ else 0) = _
  rw [turnBead_length]
  exact if_congr (h _) rfl rfl

/-- The seam points of the reversed sequence are the flipped seam points. -/
theorem seamRelation_rev {γ T ℓ : ℝ} (hℓ : 0 ≤ ℓ) (D : BeadSequence)
    (htot : ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ) (x y : ℝ) :
    seamRelation γ (revBeads T D) (Ioo 0 T) x y ↔ seamRelation γ D (Ioo 0 T) (ℓ - y) (ℓ - x) := by
  let h : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun z => (ℓ - z.2, ℓ - z.1)
      invFun := fun z => (ℓ - z.2, ℓ - z.1)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hsplit : ∀ s (A B : Set ℝ), Disjoint A B → A ∪ B = Ioo 0 T →
      (sideMass γ D s B).toReal = ℓ - (sideMass γ D s A).toReal := by
    intro s A B hd hu
    have h1 := sideMass_union γ D s hd
    rw [hu, htot] at h1
    have hA : sideMass γ D s A ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ℓ)) (h1 ▸ le_self_add)
    have hB : sideMass γ D s B ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ℓ)) (h1 ▸ le_add_self)
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal hℓ, ENNReal.toReal_add hA hB] at h2
    linarith
  set G : BeadSequence → Set (ℝ × ℝ) := fun D' => {z | ∃ n, (D' n).1 ∈ Ioo 0 T ∧
    (z = beadTotals γ D' (Ioo 0 (D' n).1) ∨ z = beadTotals γ D' (Ioc 0 (D' n).1))} with hG
  have key : ∀ n, (D n).1 ∈ Ioo 0 T →
      beadTotals γ (revBeads T D) (Ioo 0 (T - (D n).1))
        = h (beadTotals γ D (Ioc 0 (D n).1)) ∧
      beadTotals γ (revBeads T D) (Ioc 0 (T - (D n).1))
        = h (beadTotals γ D (Ioo 0 (D n).1)) := by
    intro n hn
    set t := (D n).1 with ht
    have e1 : ∀ s, sideMass γ (revBeads T D) s (Ioo 0 (T - t)) = sideMass γ D s.opp (Ioo t T) :=
      fun s => sideMass_rev γ T D s fun x => by
        constructor
        · intro hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
        · intro hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have e2 : ∀ s, sideMass γ (revBeads T D) s (Ioc 0 (T - t)) = sideMass γ D s.opp (Ico t T) :=
      fun s => sideMass_rev γ T D s fun x => by
        constructor
        · intro hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
        · intro hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have s1 : ∀ s, (sideMass γ D s (Ioo t T)).toReal = ℓ - (sideMass γ D s (Ioc 0 t)).toReal :=
      fun s => hsplit s _ _ (Set.disjoint_left.2 fun x hx hx' => absurd hx'.1 (not_lt.2 hx.2))
        (Ioc_union_Ioo_eq_Ioo hn.1.le hn.2)
    have s2 : ∀ s, (sideMass γ D s (Ico t T)).toReal = ℓ - (sideMass γ D s (Ioo 0 t)).toReal :=
      fun s => hsplit s _ _ (Set.disjoint_left.2 fun x hx hx' => absurd hx'.1 (not_le.2 hx.2))
        (Ioo_union_Ico_eq_Ioo hn.1 hn.2.le)
    constructor
    · refine Prod.ext ?_ ?_
      · show (sideMass γ (revBeads T D) .left _).toReal = ℓ - (sideMass γ D .right _).toReal
        rw [e1]; exact s1 .right
      · show (sideMass γ (revBeads T D) .right _).toReal = ℓ - (sideMass γ D .left _).toReal
        rw [e1]; exact s1 .left
    · refine Prod.ext ?_ ?_
      · show (sideMass γ (revBeads T D) .left _).toReal = ℓ - (sideMass γ D .right _).toReal
        rw [e2]; exact s2 .right
      · show (sideMass γ (revBeads T D) .right _).toReal = ℓ - (sideMass γ D .left _).toReal
        rw [e2]; exact s2 .left
  have hmem : ∀ n, (revBeads T D n).1 ∈ Ioo 0 T ↔ (D n).1 ∈ Ioo 0 T := fun n => by
    show T - (D n).1 ∈ Ioo 0 T ↔ _
    constructor
    · intro hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · intro hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have himg : G (revBeads T D) = h '' G D := by
    apply Subset.antisymm
    · rintro z ⟨n, hn, hz⟩
      have hn' := (hmem n).1 hn
      rcases hz with rfl | rfl
      · exact ⟨_, ⟨n, hn', Or.inr rfl⟩, (key n hn').1.symm⟩
      · exact ⟨_, ⟨n, hn', Or.inl rfl⟩, (key n hn').2.symm⟩
    · rintro _ ⟨z, ⟨n, hn, hz⟩, rfl⟩
      refine ⟨n, (hmem n).2 hn, ?_⟩
      rcases hz with rfl | rfl
      · exact Or.inr (key n hn).2.symm
      · exact Or.inl (key n hn).1.symm
  show (x, y) ∈ closure (G (revBeads T D)) ↔ (ℓ - y, ℓ - x) ∈ closure (G D)
  rw [himg, ← h.image_closure]
  constructor
  · rintro ⟨z, hz, hzx⟩
    have : z = (ℓ - y, ℓ - x) := by
      have h2 := congrArg h.symm hzx
      rw [h.symm_apply_apply] at h2
      exact h2
    rwa [this] at hz
  · intro hz
    exact ⟨_, hz, Prod.ext (sub_sub_cancel _ _) (sub_sub_cancel _ _)⟩

/-! ### The weld -/

theorem weld_reverses (γ ℓ T : ℝ) (D : BeadSequence) (A : Curve) (h : diagonalWeld γ ℓ D T A) :
    diagonalWeld γ ℓ (revBeads T D) T (invertedReverse A) := by
  obtain ⟨⟨hs, hf, hopen⟩, E, hE, hord, hLR, hmass, hcl⟩ := h
  obtain ⟨hcont, hmono, hc0, hc1, hquot, t0, ht0, hmid, hhalf⟩ := hcl
  have hsf : A.start ≠ A.finish := by rw [hs, hf]; exact OnePoint.coe_ne_infty 0
  obtain ⟨e, he⟩ := invertedReverse_run hsf
  set A' := invertedReverse A with hA'
  have hs' : A'.start = pt 0 := by
    have h1 := he 0
    rw [show e 0 = 0 from map_bot e] at h1
    refine Eq.trans h1 ?_
    have : A.run (1 - ((0 : unitInterval) : ℝ)) = pole := by
      rw [Set.Icc.coe_zero, sub_zero]; exact hf
    rw [this, SphereTopology.invert_pole]
  have hf' : A'.finish = pole := by
    have h1 := he 1
    rw [show e 1 = 1 from map_top e] at h1
    refine Eq.trans h1 ?_
    have : A.run (1 - ((1 : unitInterval) : ℝ)) = pt 0 := by
      rw [Set.Icc.coe_one, sub_self]; exact hs
    rw [this, SphereTopology.invert_pt_zero]
  have hrun : ∀ τ ∈ unitInterval, A'.run τ = invert (A.run (1 - ext e.symm τ)) := by
    intro τ hτ
    have h1 := he (e.symm ⟨τ, hτ⟩)
    rw [e.apply_symm_apply] at h1
    rw [ext_of_mem e.symm hτ]
    exact h1
  have hinj : Function.Injective invert := SphereTopology.invertHomeo.injective
  have hJ : ∀ n, (revBeads T D n).1 ∈ Ioo 0 T ↔ (D n).1 ∈ Ioo 0 T := fun n => by
    show T - (D n).1 ∈ Ioo 0 T ↔ _
    constructor
    · intro hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · intro hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hbank : ∀ n, (D n).1 ∈ Ioo 0 T → ∀ s,
      Continuous ((E n).bank s) ∧ ∀ y, (E n).bank s y ∈ Ioo (0:ℝ) 1 :=
    fun n hn s => geometry_bank (hE n hn).2 s
  have hφ : Measurable fun x => ext e (1 - x) :=
    ((ext_continuous e).comp (continuous_const.sub continuous_id)).measurable
  set m := bridgeShore γ D E T .left with hm
  have hshore : ∀ s, bridgeShore γ (revBeads T D) (fun n => revBead e (E n)) T s
      = m.map (fun x => ext e (1 - x)) := by
    intro s
    have h1 : bridgeShore γ (revBeads T D) (fun n => revBead e (E n)) T s
        = (bridgeShore γ D E T s.opp).map (fun x => ext e (1 - x)) := by
      unfold bridgeShore
      rw [Measure.map_sum hφ.aemeasurable]
      refine congrArg Measure.sum (funext fun n => ?_)
      by_cases hn : (D n).1 ∈ Ioo 0 T
      · rw [if_pos ((hJ n).2 hn), if_pos hn, revBead_length,
          Measure.map_map hφ (hbank n hn s.opp).1.measurable]
        rfl
      · rw [if_neg (mt (hJ n).1 hn), if_neg hn, Measure.map_zero]
    rw [h1]
    cases s
    · show (bridgeShore γ D E T .right).map _ = _
      rw [← hLR]
    · rfl
  have hfin : IsFiniteMeasure m := ⟨by rw [hmass]; exact ENNReal.ofReal_lt_top⟩
  have hℓ : 0 ≤ ℓ := by rw [← hc1]; exact ENNReal.toReal_nonneg
  have huniv : (m univ).toReal = ℓ := by rw [hmass, ENNReal.toReal_ofReal hℓ]
  have hclock : ∀ τ ∈ unitInterval, (m.map (fun x => ext e (1 - x)) (Icc 0 τ)).toReal
      = ℓ - (m (Icc 0 (1 - ext e.symm τ))).toReal := fun τ hτ =>
    clock_reverse (c := fun t => (m (Icc 0 t)).toReal) (fun _ => rfl) hcont hc0 hc1 huniv e hτ
  have hflip : MapsTo (fun τ => 1 - ext e.symm τ) unitInterval unitInterval := fun τ _ =>
    ⟨by linarith [(ext_mem e.symm τ).2], by linarith [(ext_mem e.symm τ).1]⟩
  have htot : ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ := by
    intro s
    have h2 : (bridgeShore γ D E T s) univ = ENNReal.ofReal ℓ := by
      cases s
      · exact hmass
      · rw [← hLR]; exact hmass
    rw [← h2]
    unfold sideMass bridgeShore
    rw [Measure.sum_apply _ MeasurableSet.univ]
    refine tsum_congr fun n => ?_
    by_cases hn : (D n).1 ∈ Ioo 0 T
    · rw [if_pos hn, if_pos hn, Measure.map_apply (hbank n hn s).1.measurable MeasurableSet.univ,
        preimage_univ]
      show _ = stripLengthLimit γ (stripShore (E n).field s) univ
      rw [(hE n hn).1]
      rfl
    · rw [if_neg hn, if_neg hn]; rfl
  refine ⟨⟨hs', hf', ?_⟩, fun n => revBead e (E n), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro x ⟨τ, hτ, rfl⟩ hx
    have h1 := ext_ioo e.symm hτ
    have h2 : 1 - ext e.symm τ ∈ Ioo (0:ℝ) 1 :=
      ⟨sub_pos.2 h1.2, sub_lt_self 1 h1.1⟩
    refine Set.disjoint_left.1 hopen (mem_image_of_mem A.run h2) ?_
    rw [hrun τ (Ioo_subset_Icc_self hτ)] at hx
    rcases hx with hx | hx
    · right
      have h3 := congrArg invert hx
      rwa [SphereTopology.invert_invert, SphereTopology.invert_pt_zero] at h3
    · left
      have h3 := congrArg invert hx
      rwa [SphereTopology.invert_invert, SphereTopology.invert_pole] at h3
  · intro n hn
    have hn' := (hJ n).1 hn
    refine ⟨?_, revBead_geometry hs hf e he hs' hf' (hE n hn').2⟩
    show stripShore (E n).field .left = stripShore (D n).2.field .left
    rw [(hE n hn').1]
  · have hidx : {n | (revBeads T D n).1 ∈ Ioo 0 T} = {n | (D n).1 ∈ Ioo 0 T} := by
      ext n; exact hJ n
    have htrace : A'.traceᶜ = SphereTopology.invertHomeo '' A.traceᶜ := by
      rw [image_compl_eq SphereTopology.invertHomeo.bijective]
      congr 1
      apply Subset.antisymm
      · rintro x ⟨τ, hτ, rfl⟩
        exact ⟨_, ⟨_, hflip hτ, rfl⟩, (hrun τ hτ).symm⟩
      · rintro x ⟨y, ⟨t, ht, rfl⟩, rfl⟩
        have h1t : 1 - t ∈ unitInterval := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        refine ⟨ext e (1 - t), ext_mem _ _, ?_⟩
        rw [hrun _ (ext_mem _ _), ext_symm e h1t, sub_sub_cancel]
        rfl
    constructor
    · rw [hidx, htrace]
      have hb := hord.1
      refine ⟨fun n hn => ?_, fun n hn k hk hnk => ?_, fun U hU => ?_⟩
      · exact SphereTopology.isComp_image SphereTopology.invertHomeo (hb.mapsTo hn)
      · exact hb.injOn hn hk (hinj.image_injective hnk)
      · have hU' : SphereTopology.invertHomeo '' U ∈ componentsOf A.traceᶜ := by
          have h1 := SphereTopology.isComp_image SphereTopology.invertHomeo hU
          rw [image_image] at h1
          have h2 : (fun x => SphereTopology.invertHomeo (SphereTopology.invertHomeo x)) = id :=
            funext SphereTopology.invert_invert
          rw [h2, image_id] at h1
          exact h1
        obtain ⟨n, hn, h3⟩ := hb.surjOn hU'
        refine ⟨n, hn, ?_⟩
        show invert '' (E n).openDisk = U
        have h4 : (E n).openDisk = SphereTopology.invertHomeo '' U := h3
        rw [h4, image_image]
        have h2 : (fun x => invert (SphereTopology.invertHomeo x)) = id :=
          funext SphereTopology.invert_invert
        rw [h2, image_id]
    · intro n k hn hk hnk s y z
      have hn' := (hJ n).1 hn
      have hk' := (hJ k).1 hk
      have hlt : (D k).1 < (D n).1 := by
        have : T - (D n).1 < T - (D k).1 := hnk
        linarith
      have h1 := hord.2 k n hk' hn' hlt s.opp z y
      have h2 := (hbank n hn' s.opp).2 y
      have h3 := (hbank k hk' s.opp).2 z
      exact ext_strict e ⟨by linarith [h2.2], by linarith [h2.1]⟩
        ⟨by linarith [h3.2], by linarith [h3.1]⟩ (sub_lt_sub_left h1 1)
  · rw [hshore, hshore]
  · rw [hshore, Measure.map_apply hφ MeasurableSet.univ, preimage_univ, hmass]
  · have hc' : ∀ τ ∈ unitInterval,
        (bridgeShore γ (revBeads T D) (fun n => revBead e (E n)) T .left (Icc 0 τ)).toReal
          = ℓ - (m (Icc 0 (1 - ext e.symm τ))).toReal := fun τ hτ => by
      rw [hshore]; exact hclock τ hτ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ContinuousOn.congr ?_ hc'
      exact continuousOn_const.sub
        (hcont.comp (continuous_const.sub (ext_continuous _)).continuousOn hflip)
    · intro x hx y hy hxy
      refine (hc' x hx).trans_lt (lt_of_lt_of_eq ?_ (hc' y hy).symm)
      exact sub_lt_sub_left (hmono (hflip hy) (hflip hx)
        (sub_lt_sub_left (ext_strict e.symm hx hy hxy) 1)) ℓ
    · refine (hc' 0 (left_mem_Icc.2 zero_le_one)).trans ?_
      rw [ext_zero, sub_zero]
      exact sub_eq_zero.2 hc1.symm
    · refine (hc' 1 (right_mem_Icc.2 zero_le_one)).trans ?_
      rw [ext_one, sub_self]
      exact (congrArg (ℓ - ·) hc0).trans (sub_zero ℓ)
    · intro t ht u hu
      beta_reduce
      rw [hrun t ht, hrun u hu, hinj.eq_iff, hquot _ (hflip ht) _ (hflip hu), hc' t ht, hc' u hu]
      exact (eqvGen_flip (seamRelation_rev hℓ D htot) _ _).symm
    · have ht0I := Ioo_subset_Icc_self ht0
      have h1t : 1 - t0 ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.2 ht0.2, sub_lt_self 1 ht0.1⟩
      have hback : 1 - ext e.symm (ext e (1 - t0)) = t0 := by
        rw [ext_symm e (Ioo_subset_Icc_self h1t), sub_sub_cancel]
      refine ⟨ext e (1 - t0), ext_ioo e h1t, ?_, ?_⟩
      · rw [hrun _ (ext_mem _ _), hback, hmid]
        show (if (1:ℂ) = 0 then pole else pt (1:ℂ)⁻¹) = pt 1
        rw [if_neg one_ne_zero, inv_one]
      · rw [hc' _ (ext_mem _ _), hback]
        have : (m (Icc 0 t0)).toReal = ℓ/2 := hhalf
        rw [this]; ring

end IGBlueprint.Lib.N76_4
