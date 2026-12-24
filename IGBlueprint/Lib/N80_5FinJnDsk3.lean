import IGBlueprint.Lib.N80_5FinJnDsk2

/-! # Node 80.5: `DiskLimit` (3 of 4)

Taken over from the other group, `80.5/P21_diskLimit.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real Classical

section Cut

open Complex IGBlueprint.Lib.N79_2

variable {I : AnnularCut}

theorem ringMap_injOn (hI : CutOk I) : InjOn (ringMap I) (ringSet I.modulus) := by
  intro a ha b hb h
  have h1 := (ringMap_spec hI ha).2
  have h2 := (ringMap_spec hI hb).2
  rw [h] at h1
  exact OnePoint.coe_injective (hI.map.1.2.2.1.injOn (mem_image_of_mem _ ha)
    (mem_image_of_mem _ hb) (h1.symm.trans h2))

theorem ringMap_surjOn (hI : CutOk I) : SurjOn (ringMap I) (ringSet I.modulus) (cutImage I) := by
  intro ζ hζ
  obtain ⟨x, ⟨u, hu, rfl⟩, hx⟩ := hI.map.1.2.2.1.surjOn hζ.2
  refine ⟨u, hu, ?_⟩
  have h1 := ringMap_spec hI hu
  have h2 : I.outer.diskChart (pt (ringMap I u)) = I.outer.diskChart (pt ζ) := h1.2.trans hx
  exact OnePoint.coe_injective (hI.chart.1.2.2.1.injOn (mem_image_of_mem _ h1.1)
    (mem_image_of_mem _ hζ.1) h2)

theorem ringSet_isOpen (m : ℝ) : IsOpen (ringSet m) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem strip_convex (m : ℝ) : Convex ℝ (strip m) := by
  have h : strip m = Complex.reLm ⁻¹' Ioo 0 m := rfl
  rw [h]
  exact (convex_Ioo 0 m).linear_preimage _

theorem strip_isOpen (m : ℝ) : IsOpen (strip m) := isOpen_Ioo.preimage continuous_re

/-- A branch of the logarithm of the ring around a point. -/
noncomputable def logAt (m : ℝ) (u0 v : ℂ) : ℂ := Complex.log (v / u0) + (Complex.log u0 + m)

theorem exp_logAt {m : ℝ} {u0 v : ℂ} (h0 : u0 ≠ 0) (hv : v ≠ 0) :
    cexp (logAt m u0 v - m) = v := by
  unfold logAt
  rw [show Complex.log (v / u0) + (Complex.log u0 + m) - m =
      Complex.log (v / u0) + Complex.log u0 by ring,
    Complex.exp_add, Complex.exp_log (div_ne_zero hv h0), Complex.exp_log h0, div_mul_cancel₀ v h0]

theorem ring_ne_zero {m : ℝ} {u : ℂ} (hu : u ∈ ringSet m) : u ≠ 0 := by
  intro h
  have h1 := hu.1
  rw [h, norm_zero] at h1
  exact absurd h1 (not_lt.2 (Real.exp_pos _).le)

theorem logAt_self_mem {m : ℝ} {u0 : ℂ} (hu : u0 ∈ ringSet m) : logAt m u0 u0 ∈ strip m := by
  have h0 := ring_ne_zero hu
  have h1 : logAt m u0 u0 = Complex.log u0 + m := by
    unfold logAt; rw [div_self h0, Complex.log_one, zero_add]
  have h2 : (logAt m u0 u0).re = Real.log ‖u0‖ + m := by
    rw [h1, add_re, Complex.log_re, ofReal_re]
  have h3 := (Real.lt_log_iff_exp_lt (norm_pos_iff.2 h0)).2 hu.1
  have h4 := Real.log_neg (norm_pos_iff.2 h0) hu.2
  exact ⟨by rw [h2]; linarith, by rw [h2]; linarith⟩

theorem differentiableAt_logAt {m : ℝ} {u0 : ℂ} (h0 : u0 ≠ 0) :
    DifferentiableAt ℂ (logAt m u0) u0 := by
  unfold logAt
  refine DifferentiableAt.add_const _ (DifferentiableAt.clog (differentiableAt_id.div_const u0) ?_)
  simp [h0, Complex.one_mem_slitPlane]

theorem ringMap_props (hI : CutOk I) :
    DifferentiableOn ℂ (ringMap I) (ringSet I.modulus) ∧
      ∀ w ∈ strip I.modulus, stripDisk I.modulus I.map I.outer.diskChart w ≠ 0 ∧
        ‖stripDisk I.modulus I.map I.outer.diskChart w‖ < 1 := by
  obtain ⟨hd, h0, h1⟩ := stripDisk_props hI.map hI.chart hI.sub hI.zero hI.pole_out
  refine ⟨fun u0 hu => ?_, fun w hw => ⟨h0 w hw, h1 w hw⟩⟩
  have hu0 := ring_ne_zero hu
  have hmem := logAt_self_mem hu
  have h2 : DifferentiableAt ℂ (fun v => stripDisk I.modulus I.map I.outer.diskChart
      (logAt I.modulus u0 v)) u0 :=
    (hd.differentiableAt ((strip_isOpen _).mem_nhds hmem)).comp u0 (differentiableAt_logAt hu0)
  refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_ne.mem_nhds hu0] with v hv
  rw [stripDisk_eq, exp_logAt hu0 hv]

/-- `ringMap` is open on the ring. -/
theorem ringMap_open (hI : CutOk I) {s : Set ℂ} (hs : s ⊆ ringSet I.modulus) (hso : IsOpen s) :
    IsOpen (ringMap I '' s) := by
  have hring : IsPreconnected (ringSet I.modulus) := by
    have e : ringSet I.modulus = (fun w : ℂ => cexp (w - I.modulus)) '' strip I.modulus := by
      refine Subset.antisymm (fun u hu => ?_) ?_
      · exact ⟨_, logAt_self_mem hu, exp_logAt (ring_ne_zero hu) (ring_ne_zero hu)⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact exp_sub_mem hw
    rw [e]
    exact (strip_convex _).isPreconnected.image _ (by fun_prop)
  rcases ((ringMap_props hI).1.analyticOnNhd (ringSet_isOpen _)).is_constant_or_isOpen hring with
    ⟨w, hw⟩ | h
  · exfalso
    have hm := hI.pos
    have mem : ∀ x : ℝ, x ∈ Ioo 0 I.modulus → cexp ((x:ℂ) - I.modulus) ∈ ringSet I.modulus :=
      fun x hx => exp_sub_mem (show ((x:ℂ)).re ∈ Ioo 0 I.modulus by simpa using hx)
    have h1 := mem (I.modulus / 3) ⟨by linarith, by linarith⟩
    have h2 := mem (I.modulus / 2) ⟨by linarith, by linarith⟩
    have h3 := ringMap_injOn hI h1 h2 ((hw _ h1).trans (hw _ h2).symm)
    have h4 := congrArg norm h3
    rw [norm_exp, norm_exp, Real.exp_eq_exp] at h4
    simp at h4
    linarith
  · exact h s hs hso

/-- The lift of the disk coordinate and the reading of the outer edge. -/
theorem cut_lift (hI : CutOk I) (hf : I.fits) :
    (DifferentiableOn ℂ I.diskLift (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus,
        cexp (I.diskLift w) = stripDisk I.modulus I.map I.outer.diskChart w) ∧
      Tendsto I.diskLift (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) ∧
    Continuous I.edgeAngle ∧ StrictMono I.edgeAngle ∧
      (∀ y ∈ Ioo (0:ℝ) (2 * π), I.edgeAngle y ∈ Ioo 0 (2 * π)) ∧
      ∀ y : ℝ, Tendsto (stripDisk I.modulus I.map I.outer.diskChart)
        (𝓝[strip I.modulus] ((I.modulus : ℂ) + y * Complex.I))
        (𝓝 (cexp ((I.edgeAngle y : ℂ) * Complex.I))) := by
  obtain ⟨h1, _, h3⟩ := hf
  have h := stripDisk_edge hI.pos hI.map hI.chart hI.sub hI.zero hI.pole_out h1 h3
    (fun ζ => DifferentiableOn ℂ ζ (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus,
        cexp (ζ w) = stripDisk I.modulus I.map I.outer.diskChart w) ∧
      Tendsto ζ (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) rfl
  obtain ⟨hP, he⟩ := h
  obtain ⟨hc, hm, _, hr, ht⟩ := he I.edgeAngle rfl
  exact ⟨hP, hc, hm, hr, ht⟩

/-- Periodicity of the lift, and the turn. -/
theorem cut_turn (hI : CutOk I) (hf : I.fits) :
    (∀ w ∈ strip I.modulus, I.diskLift (w + (2 * π : ℝ) * Complex.I) =
        I.diskLift w + (2 * π : ℝ) * Complex.I) ∧
      Lift (strip I.modulus) I.diskLift I.diskTurn ∧
      Tendsto I.diskTurn (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) ∧
      ContinuousOn I.diskTurn (strip I.modulus) ∧
      ∀ w ∈ strip I.modulus, I.diskTurn (w + (2 * π : ℝ) * Complex.I) = I.diskTurn w := by
  obtain ⟨⟨hd, he, h0⟩, _⟩ := cut_lift hI hf
  have hDm : IsOpen (I.fill)ᶜ := hI.fillComp.isClosed.isOpen_compl
  have hreg : I.outer.region ∩ (I.fill)ᶜ = I.region := rfl
  have hmap : Extended I.map (pt '' ringSet I.modulus) (I.outer.region ∩ (I.fill)ᶜ) := by
    rw [hreg]; exact hI.map
  obtain ⟨hper, _, τ, hτ, hτ0, _, hτp, _⟩ := disk_turn (m := I.modulus) hI.pos hmap
    hI.chart.1.2.1.1 hI.chart.1.2.1.2.isPreconnected hI.pole_out hDm
    (by rw [compl_compl]; exact hI.fillSub) (by rw [compl_compl]; exact ⟨_, hI.zeroFill⟩)
    hI.chart (by rw [hreg]; exact hI.zero) hd he h0
  have hspec : Lift (strip I.modulus) I.diskLift I.diskTurn ∧
      Tendsto I.diskTurn (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) :=
    Classical.epsilon_spec (p := fun a => Lift (strip I.modulus) I.diskLift a ∧
      Tendsto a (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) ⟨τ, hτ, hτ0⟩
  obtain ⟨_, _, τ', hτ', hτ'0, hτ'h, hτ'p, huniq⟩ := disk_turn (m := I.modulus) hI.pos hmap
    hI.chart.1.2.1.1 hI.chart.1.2.1.2.isPreconnected hI.pole_out hDm
    (by rw [compl_compl]; exact hI.fillSub) (by rw [compl_compl]; exact ⟨_, hI.zeroFill⟩)
    hI.chart (by rw [hreg]; exact hI.zero) hd he h0
  have heq : EqOn I.diskTurn τ' (strip I.modulus) := huniq _ hspec.1 hspec.2
  refine ⟨hper, hspec.1, hspec.2, hspec.1.1, fun w hw => ?_⟩
  have hw' : w + (2 * π : ℝ) * Complex.I ∈ strip I.modulus := by
    change (w + (2 * π : ℝ) * Complex.I).re ∈ Ioo 0 I.modulus
    simpa [strip] using hw
  rw [heq hw', heq hw, hτ'p w hw]

/-- The regular mean solves the cylinder problem. -/
theorem cut_cyl (p : PairParameters) (hI : CutOk I) (hf : I.fits) :
    IsCylinder I.modulus p.r I.driver I.force (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r)
      (readSteps (jumpSteps I.outer.jumps) I.edgeAngle (2 * π)) (I.regularMean p) := by
  obtain ⟨_, hc, hm, _, _⟩ := cut_lift hI hf
  have hrb : I.rightBank = readSteps (jumpSteps I.outer.jumps) I.edgeAngle (2 * π) := rfl
  have hiff : ∀ u, I.harmonicCylinder p u ↔
      IsCylinder I.modulus p.r I.driver I.force (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r)
        (readSteps (jumpSteps I.outer.jumps) I.edgeAngle (2 * π)) u := by
    intro u
    have hl : ∀ y : ℝ, I.leftHeight p y + AnnularCut.γ p * y =
        leftData p.r I.driver I.force (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r) y +
          p.r / (2 * π) * y := fun y => rfl
    have hr : ∀ y : ℝ, I.rightHeight p y + AnnularCut.γ p * y =
        rightData p.r (readSteps (jumpSteps I.outer.jumps) I.edgeAngle (2 * π)).value y +
          p.r / (2 * π) * y := fun y => rfl
    have hd : ∀ z : ℂ, deck 1 z = z + (2 * π : ℝ) * Complex.I := by
      intro z
      unfold deck fullTurn
      push_cast; ring
    unfold AnnularCut.harmonicCylinder IsCylinder
    simp only [hl, hr, hd, hrb]
    exact Iff.rfl
  obtain ⟨u, hu⟩ := exists_isCylinder hI.pos p.r I.driver I.force (-π * chi p.q / 2) (-lam p.q)
    (lam p.q - p.r) I.outer.jumps hc hm.injective
  exact (hiff _).1 (Classical.epsilon_spec (p := I.harmonicCylinder p) ⟨u, (hiff u).2 hu⟩)

/-- The mean of the field read along the strip. -/
noncomputable def stripMean (p : PairParameters) (I : AnnularCut) (w : ℂ) : ℝ :=
  I.regularMean p w + AnnularCut.γ p * ((I.diskLift w).im - w.im) + chi p.q * I.diskTurn w

theorem strip_add {m : ℝ} {w : ℂ} (hw : w ∈ strip m) (y : ℝ) : w + y * Complex.I ∈ strip m := by
  change (w + y * Complex.I).re ∈ Ioo 0 m
  simpa [strip] using hw

theorem stripMean_props (p : PairParameters) (hI : CutOk I) (hf : I.fits) :
    ContinuousOn (stripMean p I) (strip I.modulus) ∧
      ∀ w ∈ strip I.modulus, ∀ k : ℤ,
        stripMean p I (w + k * ((2 * π : ℝ) * Complex.I)) = stripMean p I w := by
  obtain ⟨⟨hd, _, _⟩, _⟩ := cut_lift hI hf
  obtain ⟨hper, _, _, htc, htp⟩ := cut_turn hI hf
  obtain ⟨hh, hcp, _⟩ := cut_cyl p hI hf
  constructor
  · have h1 : ContinuousOn (I.regularMean p) (strip I.modulus) := fun w hw =>
      (hh w hw).1.continuousAt.continuousWithinAt
    have h2 : ContinuousOn (fun w => (I.diskLift w).im - w.im) (strip I.modulus) :=
      (Complex.continuous_im.comp_continuousOn hd.continuousOn).sub
        Complex.continuous_im.continuousOn
    exact (h1.add (continuousOn_const.mul h2)).add (continuousOn_const.mul htc)
  · have h1 : ∀ w ∈ strip I.modulus,
        stripMean p I (w + (2 * π : ℝ) * Complex.I) = stripMean p I w := by
      intro w hw
      unfold stripMean
      rw [hcp w hw, hper w hw, htp w hw, add_im, add_im]
      ring
    intro w hw k
    have hs : ∀ j : ℤ, w + j * ((2 * π : ℝ) * Complex.I) ∈ strip I.modulus := by
      intro j
      have h := strip_add hw (j * (2 * π))
      rwa [show ((j * (2 * π) : ℝ) : ℂ) * Complex.I = j * ((2 * π : ℝ) * Complex.I) by
        push_cast; ring] at h
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [← ih, ← h1 _ (hs n)]
      congr 1
      push_cast; ring
    | pred n ih =>
      rw [← ih, ← h1 _ (hs (-(n:ℤ) - 1))]
      congr 1
      push_cast; ring

/-- The physical mean at a point of the region is read at any point of the strip that lands there. -/
theorem physicalMean_eq (p : PairParameters) (hI : CutOk I) (hf : I.fits) {w : ℂ}
    (hw : w ∈ strip I.modulus) :
    I.physicalMean p (localCoord I.outer.diskChart (ringMap I (cexp (w - I.modulus)))) =
      stripMean p I w := by
  set ζ := ringMap I (cexp (w - I.modulus)) with hζ
  have h1 := ringMap_spec hI (exp_sub_mem hw)
  rw [← hζ] at h1
  have h2 : pt (localCoord I.outer.diskChart ζ) = I.outer.diskChart (pt ζ) :=
    (chart_conf hI.chart hI.pole_out).2 ζ h1.1
  set k : ℤ := ⌊w.im / (2 * π)⌋ with hk
  set w0 : ℂ := w + ((-k : ℤ) : ℂ) * ((2 * π : ℝ) * Complex.I) with hw0
  have h2π : (0:ℝ) < 2 * π := by positivity
  have hw0r : w0.re = w.re := by simp [hw0]
  have hw0i : w0.im = turnPart w.im := by
    simp [hw0, turnPart, ← hk]; ring
  have hexp : cexp (w0 - I.modulus) = cexp (w - I.modulus) := by
    rw [show w0 - I.modulus = w - I.modulus + ((-k : ℤ) : ℂ) * (2 * π * Complex.I) by
      rw [hw0]; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hlp : ∀ v : ℂ, I.logPoint v = I.map (pt (cexp (v - I.modulus))) := fun v => rfl
  have hex : ∃ v : ℂ, v.re ∈ Ioo 0 I.modulus ∧ v.im ∈ Ico 0 fullTurn ∧
      I.logPoint v = pt (localCoord I.outer.diskChart ζ) := by
    refine ⟨w0, hw0r ▸ hw, hw0i ▸ turnPart_mem _, ?_⟩
    rw [hlp, hexp, h2, h1.2]
  obtain ⟨hvr, hvi, hvl⟩ := Classical.epsilon_spec hex
  set v := Classical.epsilon (fun v : ℂ => v.re ∈ Ioo 0 I.modulus ∧ v.im ∈ Ico 0 fullTurn ∧
      I.logPoint v = pt (localCoord I.outer.diskChart ζ)) with hv
  have hv0 : v = w0 := by
    have h3 : I.map (pt (cexp (v - I.modulus))) = I.map (pt (cexp (w - I.modulus))) := by
      rw [← hlp, hvl, h2, h1.2]
    have h4 : cexp (v - I.modulus) = cexp (w0 - I.modulus) := by
      rw [hexp]
      exact OnePoint.coe_injective (hI.map.1.2.2.1.injOn
        (mem_image_of_mem _ (exp_sub_mem (show v ∈ strip I.modulus from hvr)))
        (mem_image_of_mem _ (exp_sub_mem hw)) h3)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
    have h5 : v.im = w0.im + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    have h6 := turnPart_mem w.im
    rw [← hw0i] at h6
    have h7 : (n:ℝ) = 0 := by
      have h8 : v.im < 2 * π := hvi.2
      have h9 : 0 ≤ v.im := hvi.1
      have h10 : -1 < (n:ℝ) := by nlinarith [h6.2]
      have h11 : (n:ℝ) < 1 := by nlinarith [h6.1]
      have h12 : -1 < n := by exact_mod_cast h10
      have h13 : n < 1 := by exact_mod_cast h11
      have : n = 0 := by omega
      simp [this]
    have h14 : n = 0 := by exact_mod_cast h7
    rw [h14] at hn
    simpa using congrArg (· + (I.modulus : ℂ)) hn
  have h15 : I.physicalMean p (localCoord I.outer.diskChart ζ) = stripMean p I v := rfl
  rw [h15, hv0, hw0]
  exact (stripMean_props p hI hf).2 w hw _

/-- The physical mean read in the disk is continuous. -/
theorem continuousOn_meanDisk (p : PairParameters) (hI : CutOk I) (hf : I.fits) :
    IsOpen (cutImage I) ∧
      ContinuousOn (fun ζ => I.physicalMean p (localCoord I.outer.diskChart ζ)) (cutImage I) := by
  have himg : cutImage I = ringMap I '' ringSet I.modulus := by
    refine Subset.antisymm (ringMap_surjOn hI) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ringMap_mem hI hu
  have hopen : IsOpen (cutImage I) := himg ▸ ringMap_open hI Subset.rfl (ringSet_isOpen _)
  refine ⟨hopen, fun ζ0 hζ0 => ?_⟩
  set inv := Function.invFunOn (ringMap I) (ringSet I.modulus) with hinv
  have hex : ∀ ζ ∈ cutImage I, ∃ u ∈ ringSet I.modulus, ringMap I u = ζ := fun ζ hζ =>
    ringMap_surjOn hI hζ
  have hmem : ∀ ζ ∈ cutImage I, inv ζ ∈ ringSet I.modulus := fun ζ hζ =>
    Function.invFunOn_mem (hex ζ hζ)
  have heq : ∀ ζ ∈ cutImage I, ringMap I (inv ζ) = ζ := fun ζ hζ =>
    Function.invFunOn_eq (hex ζ hζ)
  set u0 := inv ζ0 with hu0
  have hu0m := hmem ζ0 hζ0
  rw [← hu0] at hu0m
  have hne := ring_ne_zero hu0m
  have hic : ContinuousAt inv ζ0 := by
    refine (nhds_basis_opens (inv ζ0)).tendsto_right_iff.2 fun s hs => ?_
    have h1 : IsOpen (ringMap I '' (s ∩ ringSet I.modulus)) :=
      ringMap_open hI inter_subset_right (hs.2.inter (ringSet_isOpen _))
    have h2 : ζ0 ∈ ringMap I '' (s ∩ ringSet I.modulus) :=
      ⟨u0, ⟨hu0 ▸ hs.1, hu0m⟩, heq ζ0 hζ0⟩
    filter_upwards [h1.mem_nhds h2] with ζ hζ
    obtain ⟨u, ⟨hus, hur⟩, rfl⟩ := hζ
    have h3 : inv (ringMap I u) = u :=
      ringMap_injOn hI (hmem _ (ringMap_mem hI hur)) hur (heq _ (ringMap_mem hI hur))
    rw [h3]; exact hus
  have hw : ContinuousAt (fun ζ => logAt I.modulus u0 (inv ζ)) ζ0 :=
    ContinuousAt.comp (g := logAt I.modulus u0) (f := inv)
      (hu0 ▸ (differentiableAt_logAt hne).continuousAt) hic
  have hG : ContinuousAt (stripMean p I) (logAt I.modulus u0 (inv ζ0)) := by
    rw [← hu0]
    exact (stripMean_props p hI hf).1.continuousAt
      ((strip_isOpen _).mem_nhds (logAt_self_mem hu0m))
  have hcomp : ContinuousAt (fun ζ => stripMean p I (logAt I.modulus u0 (inv ζ))) ζ0 :=
    ContinuousAt.comp (g := stripMean p I) (f := fun ζ => logAt I.modulus u0 (inv ζ)) hG hw
  refine (hcomp.congr_of_eventuallyEq ?_).continuousWithinAt
  have h5 : ∀ᶠ ζ in 𝓝 ζ0, logAt I.modulus u0 (inv ζ) ∈ strip I.modulus :=
    hw.preimage_mem_nhds ((strip_isOpen _).mem_nhds (by rw [← hu0]; exact logAt_self_mem hu0m))
  filter_upwards [h5, hopen.mem_nhds hζ0] with ζ hζs hζ
  have h6 := ring_ne_zero (hmem ζ hζ)
  rw [← physicalMean_eq p hI hf hζs, exp_logAt hne h6, heq ζ hζ]

/-- **Deep cuts.** Uniformly over the cuts of large modulus: near the outer circle the lift is close to the identity, the turn
is small, the outer edge is read almost by the identity, and the disk annulus is covered. -/
theorem cut_far (M ε : ℝ) (hM : 2 ≤ M) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ L0 : ℝ, ∀ I : AnnularCut, CutOk I → I.fits → L0 ≤ I.modulus →
      (∀ w ∈ strip I.modulus, I.modulus - M < w.re →
        ‖I.diskLift w - (w - I.modulus)‖ ≤ ε ∧ |I.diskTurn w| ≤ 2 * ε) ∧
      (∀ y : ℝ, |I.edgeAngle y - y| ≤ ε) ∧
      ∀ ζ : ℂ, Real.exp (-(M - 1)) < ‖ζ‖ → ‖ζ‖ < 1 →
        ∃ w ∈ strip I.modulus, I.modulus - M < w.re ∧ ringMap I (cexp (w - I.modulus)) = ζ := by
  obtain ⟨L1, hL1⟩ := strip_decay (M := M + 1) (ε := ε) (by linarith) hε
  refine ⟨max L1 (M + 1), fun I hI hf hIm => ?_⟩
  set m := I.modulus with hm
  have hm0 : 0 < m := hI.pos
  have hmM : M + 1 ≤ m := (le_max_right _ _).trans hIm
  obtain ⟨⟨hd, hexp, h0⟩, _, _, _, hedge⟩ := cut_lift hI hf
  obtain ⟨hper, hlift, ht0, htc, _⟩ := cut_turn hI hf
  have hprops := (ringMap_props hI).2
  rw [← hm] at hd hexp h0 hedge hper hlift ht0 htc hprops
  set g : ℂ → ℂ := fun z => I.diskLift (z + m) - z with hg
  set S : Set ℂ := {z | z.re ∈ Ioo (-m) 0} with hS
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_re
  have hshift : ∀ z ∈ S, z + m ∈ strip m := by
    intro z hz
    change (z + (m:ℂ)).re ∈ Ioo 0 m
    rw [add_re, ofReal_re]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hgd : DifferentiableOn ℂ g S := by
    intro z hz
    exact (((hd.differentiableAt ((strip_isOpen _).mem_nhds (hshift z hz))).comp z
      (differentiableAt_id.add_const _)).sub differentiableAt_id).differentiableWithinAt
  have hgper : ∀ z : ℂ, z.re ∈ Ioo (-m) 0 → g (z + 2 * π * Complex.I) = g z := by
    intro z hz
    have h1 := hper _ (hshift z hz)
    rw [show ((2 * π : ℝ) : ℂ) = 2 * (π:ℂ) by push_cast; ring] at h1
    simp only [hg]
    rw [show z + 2 * π * Complex.I + m = z + m + 2 * π * Complex.I by ring, h1]
    ring
  have hneg : ∀ w ∈ strip m, (I.diskLift w).re < 0 := by
    intro w hw
    have h1 := (hprops w hw).2
    rw [← hexp w hw, norm_exp, Real.exp_lt_one_iff] at h1
    exact h1
  have hgre : ∀ z : ℂ, z.re ∈ Ioo (-m) 0 → (g z).re ≤ -z.re := by
    intro z hz
    have h1 := hneg _ (hshift z hz)
    simp only [hg, sub_re]
    linarith
  -- the real part of the lift tends to zero uniformly at the outer edge
  have hunif : ∀ η > 0, ∃ δ > 0, ∀ z : ℂ, z.re ∈ Ioo (-δ) 0 → |(g z).re| ≤ η := by
    intro η hη
    set A : Set ℂ := {w | w ∈ strip m → |(I.diskLift w).re| < η / 2} with hA
    set K : Set ℂ := (fun y : ℝ => (m:ℂ) + y * Complex.I) '' Icc 0 (2 * π) with hK
    have hKc : IsCompact K := isCompact_Icc.image (by fun_prop)
    have hKA : K ⊆ interior A := by
      rintro _ ⟨y, _, rfl⟩
      rw [mem_interior_iff_mem_nhds]
      have h1 : Tendsto (fun w => Real.log ‖stripDisk m I.map I.outer.diskChart w‖)
          (𝓝[strip m] ((m:ℂ) + y * Complex.I)) (𝓝 0) := by
        have h2 := (hedge y).norm
        rw [norm_exp_ofReal_mul_I] at h2
        have h3 := h2.log one_ne_zero
        rwa [Real.log_one] at h3
      have h4 : ∀ᶠ w in 𝓝[strip m] ((m:ℂ) + y * Complex.I),
          |Real.log ‖stripDisk m I.map I.outer.diskChart w‖| < η / 2 := by
        have := h1.abs
        rw [abs_zero] at this
        exact this.eventually (gt_mem_nhds (half_pos hη))
      rw [eventually_nhdsWithin_iff] at h4
      filter_upwards [h4] with w hw hws
      have h5 := hw hws
      rwa [← hexp w hws, norm_exp, Real.log_exp] at h5
    obtain ⟨δ, hδ, hsub⟩ := hKc.exists_thickening_subset_open isOpen_interior hKA
    refine ⟨min (min δ m) (η / 2), lt_min (lt_min hδ hm0) (half_pos hη), fun z hz => ?_⟩
    have hzδ : -δ < z.re :=
      lt_of_le_of_lt (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _))) hz.1
    have hzm : -m < z.re :=
      lt_of_le_of_lt (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _))) hz.1
    have hzη : -(η / 2) < z.re := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hz.1
    have hzS : z ∈ S := ⟨hzm, hz.2⟩
    set k : ℤ := ⌊z.im / (2 * π)⌋ with hk
    set z' : ℂ := z - k * (2 * π * Complex.I) with hz'
    have hz're : z'.re = z.re := by simp [hz']
    have hz'im : z'.im = turnPart z.im := by simp [hz', turnPart, ← hk]; ring
    have hz'S : z' ∈ S := by change z'.re ∈ Ioo (-m) 0; rw [hz're]; exact hzS
    have hgz : g z' = g z := by
      have hp : ∀ j : ℤ, g (z' + j * (2 * π * Complex.I)) = g z' := by
        intro j
        have hmem : ∀ i : ℤ, (z' + i * (2 * π * Complex.I)).re ∈ Ioo (-m) 0 := by
          intro i
          have : (z' + i * (2 * π * Complex.I)).re = z'.re := by simp
          rw [this]; exact hz'S
        induction j using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [← ih, ← hgper _ (hmem n)]
          congr 1
          push_cast; ring
        | pred n ih =>
          rw [← ih, ← hgper _ (hmem (-(n:ℤ) - 1))]
          congr 1
          push_cast; ring
      rw [← hp k]
      congr 1
      rw [hz']; ring
    have hthick : z' + m ∈ Metric.thickening δ K := by
      refine Metric.mem_thickening_iff.2 ⟨(m:ℂ) + z'.im * Complex.I,
        ⟨z'.im, hz'im ▸ Ico_subset_Icc_self (turnPart_mem _), rfl⟩, ?_⟩
      have h6 : z' + m - ((m:ℂ) + z'.im * Complex.I) = (z'.re : ℂ) := by
        apply Complex.ext <;> simp
      rw [dist_eq_norm, h6, norm_real, Real.norm_eq_abs, hz're, abs_of_neg hz.2]
      linarith
    have h7 := interior_subset (hsub hthick) (hshift z' hz'S)
    rw [← hgz]
    have h9 := abs_lt.1 h7
    have h11 : z'.re < 0 := by rw [hz're]; exact hz.2
    have h12 : -(η / 2) < z'.re := by rw [hz're]; exact hzη
    simp only [hg, sub_re]
    rw [abs_le]
    exact ⟨by linarith [h9.1], by linarith [h9.2]⟩
  have hg0 : Tendsto g (𝓝[S] 0) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ => z + m) (𝓝[S] 0) (𝓝[strip m] (m:ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun z : ℂ => z + m) (𝓝 0) (𝓝 (m:ℂ)) :=
          (continuous_id.add continuous_const : Continuous fun z : ℂ => z + m).tendsto' 0 _
            (zero_add _)
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz using hshift z hz
    have h2 := (h0.comp h1).sub (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℂ)) (s := S)))
    rwa [sub_zero] at h2
  obtain ⟨h, hhd, heqon, hhb⟩ := hL1 m ((le_max_left _ _).trans hIm) g hgd hgper hgre hunif hg0
  set T : Set ℂ := {z | z.re ∈ Ioo (-(M + 1)) (M + 1)} with hT
  have hTo : IsOpen T := isOpen_Ioo.preimage continuous_re
  have hlift' : ∀ w ∈ strip m, m - (M + 1) < w.re → I.diskLift w = (w - m) + h (w - m) := by
    intro w hw hwm
    have h1 : (w - m).re ∈ Ioo (-(M + 1)) 0 := by
      rw [sub_re, ofReal_re]
      exact ⟨by linarith, by linarith [hw.2]⟩
    have h2 : h (w - m) = g (w - m) := heqon h1
    rw [h2]
    simp only [hg, sub_add_cancel]
    ring
  have hnorm : ∀ w ∈ strip m, m - M < w.re → ‖I.diskLift w - (w - m)‖ ≤ ε := by
    intro w hw hwm
    rw [hlift' w hw (by linarith), add_sub_cancel_left]
    refine hhb _ ?_
    rw [sub_re, ofReal_re]
    exact ⟨by linarith, by linarith [hw.2]⟩
  have hderiv : ∀ z : ℂ, z.re ∈ Ioo (-M) 1 → ‖deriv h z‖ ≤ ε := by
    intro z hz
    have hsub : Metric.closedBall z 1 ⊆ T := by
      intro v hv
      rw [Metric.mem_closedBall, dist_eq_norm] at hv
      have h1 := (abs_re_le_norm (v - z)).trans hv
      rw [sub_re, abs_le] at h1
      exact ⟨by linarith [hz.1, h1.1], by linarith [hz.2, h1.2]⟩
    have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1) (C := ε)
      (f := h) one_pos (hhd.diffContOnCl_ball hsub)
      (fun v hv => hhb v (hsub (Metric.sphere_subset_closedBall hv)))
    rwa [div_one] at h2
  -- the turn
  set W : Set ℂ := {w | w.re ∈ Ioo (m - M) m} with hW
  have hWs : W ⊆ strip m := fun w hw => ⟨by linarith [hw.1], hw.2⟩
  have hWo : IsOpen W := isOpen_Ioo.preimage continuous_re
  have hWc : IsPreconnected W := by
    have : W = Complex.reLm ⁻¹' Ioo (m - M) m := rfl
    rw [this]
    exact ((convex_Ioo _ _).linear_preimage _).isPreconnected
  set dv : ℂ → ℂ := fun w => 1 + deriv h (w - m) with hdv
  have hmemT : ∀ w ∈ W, w - m ∈ T ∧ (w - (m:ℂ)).re ∈ Ioo (-M) 1 := by
    intro w hw
    have h1 : (w - (m:ℂ)).re = w.re - m := by rw [sub_re, ofReal_re]
    refine ⟨?_, ?_⟩
    · change (w - (m:ℂ)).re ∈ Ioo (-(M + 1)) (M + 1)
      rw [h1]; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    · rw [h1]; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hdd : ∀ w ∈ W, deriv I.diskLift w = dv w := by
    intro w hw
    have h1 : I.diskLift =ᶠ[𝓝 w] fun v => (v - m) + h (v - m) := by
      filter_upwards [hWo.mem_nhds hw] with v hv
      exact hlift' v (hWs hv) (by linarith [hv.1])
    have h2 : DifferentiableAt ℂ h (w - m) := hhd.differentiableAt (hTo.mem_nhds (hmemT w hw).1)
    have h3 : HasDerivAt (fun v => (v - m) + h (v - m)) (1 + deriv h (w - m) * 1) w :=
      ((hasDerivAt_id w).sub_const _).add
        (h2.hasDerivAt.comp w ((hasDerivAt_id w).sub_const _))
    rw [h1.deriv_eq, h3.deriv, mul_one]
  have hdn : ∀ w ∈ W, ‖deriv h (w - m)‖ ≤ 1 / 4 := fun w hw =>
    (hderiv _ (hmemT w hw).2).trans hε4
  have harg : ∀ w ∈ W, |(dv w).arg| ≤ 3 / 2 * ε := by
    intro w hw
    have h1 := Complex.norm_log_one_add_half_le_self (z := deriv h (w - m))
      ((hdn w hw).trans (by norm_num))
    have h2 := (abs_im_le_norm (Complex.log (1 + deriv h (w - m)))).trans h1
    rw [Complex.log_im] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (hderiv _ (hmemT w hw).2) (by norm_num))
  have hslit : ∀ w ∈ W, dv w ∈ Complex.slitPlane := by
    intro w hw
    refine Or.inl ?_
    have h1 := (abs_re_le_norm (deriv h (w - m))).trans (hdn w hw)
    rw [abs_le] at h1
    simp only [hdv, add_re, one_re]
    linarith [h1.1]
  set kk : ℂ → ℝ := fun w => (I.diskTurn w - (dv w).arg) / (2 * π) with hkk
  have h2π : (0:ℝ) < 2 * π := by positivity
  have hkint : ∀ w ∈ W, ∃ n : ℤ, kk w = n := by
    intro w hw
    obtain ⟨hne, hpol⟩ := hlift.2 w (hWs hw)
    rw [hdd w hw] at hne hpol
    have h1 := Complex.norm_mul_exp_arg_mul_I (dv w)
    have h2 : cexp ((I.diskTurn w : ℂ) * Complex.I) = cexp (((dv w).arg : ℂ) * Complex.I) := by
      refine mul_left_cancel₀ (a := (‖dv w‖ : ℂ)) (by simpa using hne) ?_
      rw [h1]
      exact hpol.symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    refine ⟨n, ?_⟩
    have h3 := congrArg Complex.im hn
    simp at h3
    simp only [hkk]
    rw [h3]
    field_simp
    ring
  have hkc : ContinuousOn kk W := by
    have h1 : ContinuousOn dv W := by
      have h2 : ContinuousOn (deriv h) T := ((hhd.analyticOnNhd hTo).deriv).continuousOn
      refine continuousOn_const.add (h2.comp (continuousOn_id.sub continuousOn_const) ?_)
      exact fun w hw => (hmemT w hw).1
    have h3 : ContinuousOn (fun w => (dv w).arg) W := fun w hw =>
      (Complex.continuousAt_arg (hslit w hw)).comp_continuousWithinAt (h1 w hw)
    exact ((htc.mono hWs).sub h3).div_const _
  have hzero : ∃ w ∈ W, kk w = 0 := by
    have h1 : ∀ᶠ w in 𝓝[strip m] (m:ℂ), |I.diskTurn w| < 1 := by
      have := ht0.abs
      rw [abs_zero] at this
      exact this.eventually (gt_mem_nhds one_pos)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h1)
    set t : ℝ := min (δ / 2) (1 / 2) with ht
    have ht0' : 0 < t := lt_min (half_pos hδ) (by norm_num)
    have ht1 : t ≤ 1 / 2 := min_le_right _ _
    have ht2 : t ≤ δ / 2 := min_le_left _ _
    have hwW : (((m - t : ℝ)) : ℂ) ∈ W := by
      change (((m - t : ℝ)) : ℂ).re ∈ Ioo (m - M) m
      rw [ofReal_re]; exact ⟨by linarith, by linarith⟩
    refine ⟨_, hwW, ?_⟩
    have h2 : |I.diskTurn ((m - t : ℝ) : ℂ)| < 1 := by
      refine hball ?_ (hWs hwW)
      rw [dist_eq_norm, show (((m - t : ℝ)) : ℂ) - m = ((-t : ℝ) : ℂ) by push_cast; ring,
        norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht0']
      linarith
    obtain ⟨n, hn⟩ := hkint _ hwW
    have h3 : |kk ((m - t : ℝ) : ℂ)| < 1 := by
      simp only [hkk]
      rw [abs_div, abs_of_pos h2π, div_lt_one h2π]
      refine (abs_sub _ _).trans_lt ?_
      have h4 := harg _ hwW
      linarith [Real.two_le_pi]
    rw [hn] at h3 ⊢
    have h5 : |n| < 1 := by exact_mod_cast h3
    have h6 : n = 0 := Int.abs_lt_one_iff.1 h5
    simp [h6]
  have hkzero : ∀ w ∈ W, kk w = 0 := by
    intro w hw
    obtain ⟨w1, hw1, hk1⟩ := hzero
    obtain ⟨n, hn⟩ := hkint w hw
    by_contra hne
    have hn0 : n ≠ 0 := fun h' => hne (by rw [hn, h', Int.cast_zero])
    have hhalf : ∃ v ∈ W, kk v = 1 / 2 ∨ kk v = -(1 / 2) := by
      rcases lt_or_gt_of_ne hn0 with hneg' | hpos
      · have h1 : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        obtain ⟨v, hv, hvv⟩ := hWc.intermediate_value hw hw1 hkc
          (show -(1/2 : ℝ) ∈ Icc (kk w) (kk w1) by
            rw [hn, hk1]; exact ⟨by linarith, by norm_num⟩)
        exact ⟨v, hv, Or.inr hvv⟩
      · have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        obtain ⟨v, hv, hvv⟩ := hWc.intermediate_value hw1 hw hkc
          (show (1/2 : ℝ) ∈ Icc (kk w1) (kk w) by
            rw [hn, hk1]; exact ⟨by norm_num, by linarith⟩)
        exact ⟨v, hv, Or.inl hvv⟩
    obtain ⟨v, hv, hvv⟩ := hhalf
    obtain ⟨j, hj⟩ := hkint v hv
    rw [hj] at hvv
    rcases hvv with hvv | hvv
    · have : (2 * j : ℤ) = 1 := by exact_mod_cast (show (2 * (j:ℝ)) = 1 by rw [hvv]; ring)
      omega
    · have : (2 * j : ℤ) = -1 := by exact_mod_cast (show (2 * (j:ℝ)) = -1 by rw [hvv]; ring)
      omega
  -- the edge
  have hedgeA : ∀ y : ℝ, I.edgeAngle y = y + (h (y * Complex.I)).im := by
    intro y
    have hy : (y:ℂ) * Complex.I ∈ T := by
      change ((y:ℂ) * Complex.I).re ∈ Ioo (-(M + 1)) (M + 1)
      rw [mul_I_re, ofReal_im, neg_zero]
      exact ⟨by linarith, by linarith⟩
    have hne : (𝓝[strip m] ((m:ℂ) + y * Complex.I)).NeBot := by
      have h1 : Tendsto (fun t : ℝ => (m:ℂ) + y * Complex.I - t) (𝓝[>] 0)
          (𝓝[strip m] ((m:ℂ) + y * Complex.I)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun t : ℝ => (m:ℂ) + y * Complex.I - t) (𝓝 0)
              (𝓝 ((m:ℂ) + y * Complex.I)) :=
            (by fun_prop : Continuous fun t : ℝ => (m:ℂ) + y * Complex.I - t).tendsto' 0 _
              (by simp)
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hm0] with t ht
          change ((m:ℂ) + y * Complex.I - t).re ∈ Ioo 0 m
          have : ((m:ℂ) + y * Complex.I - t).re = m - t := by simp
          rw [this]
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact h1.neBot
    have h2 : Tendsto I.diskLift (𝓝[strip m] ((m:ℂ) + y * Complex.I))
        (𝓝 (y * Complex.I + h (y * Complex.I))) := by
      have h3 : ContinuousAt (fun w : ℂ => (w - m) + h (w - m)) ((m:ℂ) + y * Complex.I) := by
        have h4 : ContinuousAt h (((m:ℂ) + y * Complex.I) - m) := by
          rw [add_sub_cancel_left]
          exact (hhd.differentiableAt (hTo.mem_nhds hy)).continuousAt
        exact (continuousAt_id.sub continuousAt_const).add
          (ContinuousAt.comp (g := h) (f := fun w : ℂ => w - m) h4
            (continuousAt_id.sub continuousAt_const))
      have h5 := h3.tendsto
      rw [add_sub_cancel_left] at h5
      refine (h5.mono_left nhdsWithin_le_nhds).congr' ?_
      have h6 : ∀ᶠ w : ℂ in 𝓝 ((m:ℂ) + y * Complex.I), m - (M + 1) < w.re := by
        refine (isOpen_Ioi.preimage continuous_re).mem_nhds ?_
        change m - (M + 1) < ((m:ℂ) + y * Complex.I).re
        simp
        linarith
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h6] with w hw hwm
      exact (hlift' w hw hwm).symm
    have h7 : I.edgeAngle y =
        (limUnder (𝓝[strip m] ((m:ℂ) + y * Complex.I)) I.diskLift).im := rfl
    rw [h7, h2.limUnder_eq]
    simp
  -- the covering of the annulus
  have hRsub : {u : ℂ | Real.exp (-M) < ‖u‖ ∧ ‖u‖ < 1} ⊆ ringSet m := fun u hu =>
    ⟨(Real.exp_lt_exp.2 (by linarith)).trans hu.1, hu.2⟩
  have hform : ∀ u ∈ ringSet m, Real.exp (-M) ≤ ‖u‖ →
      ringMap I u = u * cexp (h (Complex.log u)) ∧ Complex.log u ∈ T ∧
        h (Complex.log u) = g (Complex.log u) ∧ (Complex.log u).re = Real.log ‖u‖ := by
    intro u hu huM
    have h0u := ring_ne_zero hu
    have h1 : logAt m u u = Complex.log u + m := by
      unfold logAt; rw [div_self h0u, Complex.log_one, zero_add]
    have h2 : Complex.log u + m ∈ strip m := h1 ▸ logAt_self_mem hu
    have h3 : (Complex.log u).re = Real.log ‖u‖ := Complex.log_re u
    have h4 : -M ≤ Real.log ‖u‖ :=
      (Real.le_log_iff_exp_le (norm_pos_iff.2 h0u)).2 huM
    have h5 : Real.log ‖u‖ < 0 := Real.log_neg (norm_pos_iff.2 h0u) hu.2
    have h6 : (Complex.log u).re ∈ Ioo (-(M + 1)) 0 := by
      rw [h3]; exact ⟨by linarith, h5⟩
    refine ⟨?_, ⟨h6.1, by linarith [h6.2]⟩, heqon h6, h3⟩
    have h7 := hlift' _ h2 (by rw [add_re, ofReal_re, h3]; linarith)
    rw [add_sub_cancel_right] at h7
    have h8 := hexp _ h2
    rw [h7, stripDisk_eq, ← hm, add_sub_cancel_right, Complex.exp_add, Complex.exp_log h0u] at h8
    exact h8.symm
  have hcover : {ζ : ℂ | Real.exp (-(M - 1)) < ‖ζ‖ ∧ ‖ζ‖ < 1} ⊆
      ringMap I '' {u : ℂ | Real.exp (-M) < ‖u‖ ∧ ‖u‖ < 1} := by
    set R : Set ℂ := {u : ℂ | Real.exp (-M) < ‖u‖ ∧ ‖u‖ < 1} with hR
    have hRo : IsOpen R := ringSet_isOpen M
    have hAc : IsPreconnected {ζ : ℂ | Real.exp (-(M - 1)) < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
      have e : {ζ : ℂ | Real.exp (-(M - 1)) < ‖ζ‖ ∧ ‖ζ‖ < 1} =
          cexp '' (Complex.reLm ⁻¹' Ioo (-(M - 1)) 0) := by
        refine Subset.antisymm (fun ζ hζ => ?_) ?_
        · have h0ζ : ζ ≠ 0 := by
            intro h'
            have := hζ.1
            rw [h', norm_zero] at this
            exact absurd this (not_lt.2 (Real.exp_pos _).le)
          refine ⟨Complex.log ζ, ?_, Complex.exp_log h0ζ⟩
          change (Complex.log ζ).re ∈ Ioo (-(M - 1)) 0
          rw [Complex.log_re]
          exact ⟨(Real.lt_log_iff_exp_lt (norm_pos_iff.2 h0ζ)).2 hζ.1,
            Real.log_neg (norm_pos_iff.2 h0ζ) hζ.2⟩
        · rintro _ ⟨z, hz, rfl⟩
          have hz1 : -(M - 1) < z.re := hz.1
          have hz2 : z.re < 0 := hz.2
          change Real.exp (-(M - 1)) < ‖cexp z‖ ∧ ‖cexp z‖ < 1
          rw [norm_exp]
          exact ⟨Real.exp_lt_exp.2 hz1, Real.exp_lt_one_iff.2 hz2⟩
      rw [e]
      exact ((convex_Ioo _ _).linear_preimage _).isPreconnected.image _
        Complex.continuous_exp.continuousOn
    have hnormre : ∀ u ∈ ringSet m, Real.exp (-M) ≤ ‖u‖ →
        ‖ringMap I u‖ = ‖u‖ * Real.exp (h (Complex.log u)).re ∧
          |(h (Complex.log u)).re| ≤ ε := by
      intro u hu huM
      obtain ⟨h1, h2, _, _⟩ := hform u hu huM
      refine ⟨by rw [h1, norm_mul, norm_exp], (abs_re_le_norm _).trans (hhb _ h2)⟩
    refine hAc.subset_of_closure_inter_subset (ringMap_open hI hRsub hRo) ?_ ?_
    · set u0 : ℂ := (Real.exp (-(1/2)) : ℂ) with hu0
      have hn0 : ‖u0‖ = Real.exp (-(1/2)) := by
        rw [hu0, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hu0R : u0 ∈ R := by
        refine ⟨?_, ?_⟩
        · rw [hn0]; exact Real.exp_lt_exp.2 (by linarith)
        · rw [hn0]; exact Real.exp_lt_one_iff.2 (by norm_num)
      obtain ⟨h1, h2⟩ := hnormre u0 (hRsub hu0R) hu0R.1.le
      rw [abs_le] at h2
      refine ⟨ringMap I u0, ⟨?_, ?_⟩, mem_image_of_mem _ hu0R⟩
      · rw [h1, hn0, ← Real.exp_add]
        exact Real.exp_lt_exp.2 (by linarith [h2.1])
      · rw [h1, hn0, ← Real.exp_add]
        exact Real.exp_lt_one_iff.2 (by linarith [h2.2])
    · rintro ζ ⟨hcl, hζ⟩
      obtain ⟨x, hx, hxt⟩ := mem_closure_iff_seq_limit.1 hcl
      choose u hu hux using hx
      have huc : ∀ n, u n ∈ Metric.closedBall (0:ℂ) 1 := fun n => by
        rw [mem_closedBall_zero_iff]; exact (hu n).2.le
      obtain ⟨us, _, φ, hφ, hφt⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq huc
      have hxt' : Tendsto (fun n => ringMap I (u (φ n))) atTop (𝓝 ζ) := by
        refine (hxt.comp hφ.tendsto_atTop).congr fun n => ?_
        simp only [Function.comp_apply, hux]
      have hus1 : ‖us‖ ≤ 1 :=
        le_of_tendsto' hφt.norm fun n => (hu (φ n)).2.le
      have husM : Real.exp (-M) ≤ ‖us‖ :=
        ge_of_tendsto' hφt.norm fun n => (hu (φ n)).1.le
      rcases hus1.lt_or_eq with hlt | heq1
      · have husr : us ∈ ringSet m :=
          ⟨lt_of_lt_of_le (Real.exp_lt_exp.2 (by linarith)) husM, hlt⟩
        have h1 : ContinuousAt (ringMap I) us :=
          ((ringMap_props hI).1.differentiableAt ((ringSet_isOpen _).mem_nhds husr)).continuousAt
        have h2 : ringMap I us = ζ := tendsto_nhds_unique (h1.tendsto.comp hφt) hxt'
        rcases husM.lt_or_eq with hlt' | heq'
        · exact ⟨us, ⟨hlt', hlt⟩, h2⟩
        · exfalso
          obtain ⟨h3, h4⟩ := hnormre us husr husM
          rw [abs_le] at h4
          have h5 := hζ.1
          rw [← h2, h3, ← heq', ← Real.exp_add, Real.exp_lt_exp] at h5
          linarith [h4.2]
      · exfalso
        have hn1 : Tendsto (fun n => ‖u (φ n)‖) atTop (𝓝 1) := heq1 ▸ hφt.norm
        have hpos : ∀ n, 0 < ‖u (φ n)‖ := fun n => (Real.exp_pos _).trans (hu (φ n)).1
        have hlog : Tendsto (fun n => Real.log ‖u (φ n)‖) atTop (𝓝 0) := by
          have := hn1.log one_ne_zero
          rwa [Real.log_one] at this
        have hre : Tendsto (fun n => (h (Complex.log (u (φ n)))).re) atTop (𝓝 0) := by
          refine Metric.tendsto_atTop.2 fun η hη => ?_
          obtain ⟨δ, hδ, hb⟩ := hunif (η / 2) (half_pos hη)
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlog δ hδ
          refine ⟨N, fun n hn => ?_⟩
          have h1 := hN n hn
          rw [Real.dist_eq, sub_zero] at h1 ⊢
          obtain ⟨_, _, h3, h4⟩ := hform _ (hRsub (hu (φ n))) (hu (φ n)).1.le
          have h5 : (Complex.log (u (φ n))).re ∈ Ioo (-δ) 0 := by
            rw [h4]
            exact ⟨(abs_lt.1 h1).1, Real.log_neg (hpos n) (hu (φ n)).2⟩
          rw [h3]
          exact (hb _ h5).trans_lt (half_lt_self hη)
        have h6 : Tendsto (fun n => ‖u (φ n)‖ * Real.exp (h (Complex.log (u (φ n)))).re) atTop
            (𝓝 (1 * Real.exp 0)) := hn1.mul ((Real.continuous_exp.tendsto 0).comp hre)
        rw [one_mul, Real.exp_zero] at h6
        have h7 : ‖ζ‖ = 1 := tendsto_nhds_unique
          (hxt'.norm.congr fun n => (hnormre _ (hRsub (hu (φ n))) (hu (φ n)).1.le).1) h6
        exact absurd hζ.2 (by rw [h7]; exact lt_irrefl _)
  refine ⟨fun w hw hwm => ⟨hnorm w hw hwm, ?_⟩, fun y => ?_, fun ζ h1 h2 => ?_⟩
  · have hwW : w ∈ W := ⟨hwm, hw.2⟩
    have h1 := hkzero w hwW
    simp only [hkk] at h1
    have h3 : I.diskTurn w = (dv w).arg := by
      rcases div_eq_zero_iff.1 h1 with h4 | h4
      · exact sub_eq_zero.1 h4
      · exact absurd h4 h2π.ne'
    rw [h3]
    exact (harg w hwW).trans (by linarith)
  · rw [hedgeA y, add_sub_cancel_left]
    refine (abs_im_le_norm _).trans (hhb _ ?_)
    change ((y:ℂ) * Complex.I).re ∈ Ioo (-(M + 1)) (M + 1)
    rw [mul_I_re, ofReal_im, neg_zero]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨u, hu, hur⟩ := hcover ⟨h1, h2⟩
    have hum := hRsub hu
    have h0u := ring_ne_zero hum
    have h3 : logAt m u u = Complex.log u + m := by
      unfold logAt; rw [div_self h0u, Complex.log_one, zero_add]
    have h4 : -M < Real.log ‖u‖ := (Real.lt_log_iff_exp_lt (norm_pos_iff.2 h0u)).2 hu.1
    refine ⟨Complex.log u + m, h3 ▸ logAt_self_mem hum, ?_, ?_⟩
    · rw [add_re, ofReal_re, Complex.log_re]
      linarith
    · rw [add_sub_cancel_right, Complex.exp_log h0u]
      exact hur

end Cut

section Main

open IGBlueprint.Lib.N79_2

open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

theorem asTest_coe' {U : Window} {g : ℂ → ℝ} (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (h2 : HasCompactSupport g) (h3 : tsupport g ⊆ points U) : ((asTest U g : Test U) : ℂ → ℝ) = g := by
  have hex : ∃ φ : Test U, ∀ z, φ z = g z := ⟨⟨g, h1, h2, h3⟩, fun _ => rfl⟩
  funext z
  exact Classical.epsilon_spec hex z

theorem conf_deriv_ne {F : ℂ → ℂ} {U V : Window} (hF : IsConformalBijection F U V) {z : ℂ}
    (hz : z ∈ (U : Set ℂ)) : deriv (Function.invFunOn F U) (F z) * deriv F z = 1 := by
  have hG := SupercriticalConformalCovariance.Reversal.inverse_conformal hF
  have h1 : HasDerivAt F (deriv F z) z := (hF.1.differentiableAt (U.isOpen.mem_nhds hz)).hasDerivAt
  have hFz : F z ∈ (V : Set ℂ) := hF.2.mapsTo hz
  have h2 : HasDerivAt (Function.invFunOn F U) (deriv (Function.invFunOn F U) (F z)) (F z) :=
    (hG.1.differentiableAt (V.isOpen.mem_nhds hFz)).hasDerivAt
  have h3 := h2.comp z h1
  have h4 : (Function.invFunOn F U) ∘ F =ᶠ[𝓝 z] id := by
    filter_upwards [U.isOpen.mem_nhds hz] with x hx
    exact hF.2.injOn.leftInvOn_invFunOn hx
  exact h3.unique ((hasDerivAt_id z).congr_of_eventuallyEq h4)

theorem push_apply_image {F : ℂ → ℂ} {U V : Window} (hF : IsConformalBijection F U V) (φ : Test U)
    {z : ℂ} (hz : z ∈ (U : Set ℂ)) : confPushTest hF φ (F z) * ‖deriv F z‖ ^ 2 = φ z := by
  have hFz : F z ∈ (V : Set ℂ) := hF.2.mapsTo hz
  have e0 : confPushTest hF φ (F z) = (V : Set ℂ).indicator
      (fun y => ‖deriv (Function.invFunOn F U) y‖ ^ 2 * φ (Function.invFunOn F U y)) (F z) := rfl
  have h1 : Function.invFunOn F U (F z) = z := hF.2.injOn.leftInvOn_invFunOn hz
  rw [e0, indicator_of_mem hFz]
  simp only [h1]
  have h := congrArg norm (conf_deriv_ne hF hz)
  rw [norm_mul, norm_one] at h
  calc ‖deriv (Function.invFunOn F U) (F z)‖ ^ 2 * φ z * ‖deriv F z‖ ^ 2
      = (‖deriv (Function.invFunOn F U) (F z)‖ * ‖deriv F z‖) ^ 2 * φ z := by ring
    _ = φ z := by rw [h]; ring

/-- The pulled back field is the field on the transported test function. -/
theorem pullAdd_push {F : ℂ → ℂ} {U W : Window} (hF : IsConformalBijection F U W) (h : Fld W)
    (φ : Test U) : pullAdd U F (fun _ => 0) h φ = h (confPushTest hF φ) := by
  have hsupp : ∀ φ : Test U, tsupport (confPushTest hF φ) ⊆ F '' points U := fun φ =>
    (confPushTest hF φ).tsupport_subset.trans hF.2.image_eq.symm.subset
  have hex : PullAdd F (fun _ => 0) h
      (SupercriticalConformalCovariance.ZBConformal.distPullback hF h) := by
    intro φ
    refine ⟨confPushTest hF φ, hsupp φ, fun z hz => push_apply_image hF φ hz, ?_⟩
    simp
  have hsp := Classical.epsilon_spec (p := PullAdd (U := W) (V := U) F (fun _ => 0) h) ⟨_, hex⟩
  obtain ⟨ψ, h1, h2, h3⟩ := hsp φ
  have e : ψ = confPushTest hF φ := by
    apply DFunLike.ext
    intro y
    by_cases hy : y ∈ (W : Set ℂ)
    · obtain ⟨z, hz, rfl⟩ := hF.2.surjOn hy
      have hne : ‖deriv F z‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.2 (right_ne_zero_of_mul_eq_one (conf_deriv_ne hF hz)))
      exact mul_right_cancel₀ hne ((h2 z hz).trans (push_apply_image hF φ hz).symm)
    · have a : y ∉ tsupport ψ := fun hm => hy (hF.2.image_eq.subset (h1 hm))
      have b : y ∉ tsupport (confPushTest hF φ) := fun hm => hy (hF.2.image_eq.subset (hsupp φ hm))
      rw [image_eq_zero_of_notMem_tsupport a, image_eq_zero_of_notMem_tsupport b]
  unfold pullAdd
  rw [h3, e]
  simp

theorem disc_image_open {F : ℂ → ℂ} {V : Set ℂ} (hF : IsConformalBijection F D V) {s : Set ℂ}
    (hs : s ⊆ D) (hso : IsOpen s) : IsOpen (F '' s) := by
  have hD : IsOpen D := Metric.isOpen_ball
  have hDc : IsPreconnected D := (convex_ball (0:ℂ) 1).isPreconnected
  rcases (hF.1.analyticOnNhd hD).is_constant_or_isOpen hDc with ⟨w, hw⟩ | h
  · exfalso
    have h1 : (0:ℂ) ∈ D := Metric.mem_ball_self one_pos
    have h2 : (1/2:ℂ) ∈ D := by
      change (1/2:ℂ) ∈ Metric.ball (0:ℂ) 1
      rw [mem_ball_zero_iff]; norm_num
    have := hF.2.injOn h1 h2 ((hw _ h1).trans (hw _ h2).symm)
    norm_num at this
  · exact h s hs hso

theorem turnPart_of_mem {y : ℝ} (hy : y ∈ Ico 0 (2 * π)) : turnPart y = y := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  have h : ⌊y / (2 * π)⌋ = 0 :=
    Int.floor_eq_zero_iff.2 ⟨div_nonneg hy.1 h2π.le, (div_lt_one h2π).2 hy.2⟩
  unfold turnPart
  rw [h]
  simp

/-- A disintegration of a probability law integrates bounded functions fibre by fibre. -/
theorem given_integral {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → X} {K : X → Measure Ω} (hG : Given P F id K) :
    ∃ κ : X → Measure Ω, Measurable κ ∧ (∀ I, IsProbabilityMeasure (κ I)) ∧
      κ =ᵐ[P.map F] K ∧ ∀ f : Ω → ℂ, Measurable f → (∀ y, ‖f y‖ ≤ 1) →
        ∫ y, f y ∂P = ∫ x, ∫ y, f y ∂κ (F x) ∂P := by
  obtain ⟨hF, _, hK, hKp, hfib⟩ := hG
  classical
  set κ : X → Measure Ω := fun I => if (hK.mk K I) univ = 1 then hK.mk K I else P with hκ
  have hκm : Measurable κ :=
    Measurable.ite ((Measure.measurable_coe MeasurableSet.univ).comp hK.measurable_mk
      (measurableSet_singleton 1)) hK.measurable_mk measurable_const
  have hκp : ∀ I, IsProbabilityMeasure (κ I) := by
    intro I
    by_cases h : (hK.mk K I) univ = 1
    · have e : κ I = hK.mk K I := if_pos h
      rw [e]; exact ⟨h⟩
    · have e : κ I = P := if_neg h
      rw [e]; infer_instance
  have hae : κ =ᵐ[P.map F] K := by
    filter_upwards [hK.ae_eq_mk, hKp] with I h1 h2
    have h3 : (hK.mk K I) univ = 1 := by rw [← h1]; exact h2.measure_univ
    have e : κ I = hK.mk K I := if_pos h3
    rw [e, h1]
  have hbind : (P.map F).bind κ = P := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.bind_apply hB hκm.aemeasurable,
      lintegral_congr_ae (g := fun I => K I B) (hae.mono fun I hI => by rw [hI]),
      lintegral_map' (f := fun I => K I B) ((Measure.measurable_coe hB).comp_aemeasurable hK) hF]
    have h := hfib univ B MeasurableSet.univ hB
    simpa using h.symm
  refine ⟨κ, hκm, hκp, hae, fun f hf hfb => ?_⟩
  let η : ProbabilityTheory.Kernel X Ω := ⟨κ, hκm⟩
  have : ProbabilityTheory.IsMarkovKernel η := ⟨hκp⟩
  have hc : (η.comp (ProbabilityTheory.Kernel.const Unit (P.map F))) () = P := by
    rw [ProbabilityTheory.Kernel.comp_apply, ProbabilityTheory.Kernel.const_apply]
    exact hbind
  have : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  have hfi : Integrable f ((η.comp (ProbabilityTheory.Kernel.const Unit (P.map F))) ()) := by
    rw [hc]
    exact Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hfb)
  have h := ProbabilityTheory.Kernel.integral_comp hfi
  rw [hc, ProbabilityTheory.Kernel.const_apply] at h
  rw [h, integral_map hF]
  · rfl
  · exact (hf.stronglyMeasurable.integral_kernel (κ := η)).aestronglyMeasurable

end Main

section Final

open IGBlueprint.Lib.N79_2

open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

end Final

end IGBlueprint.Root80_5
