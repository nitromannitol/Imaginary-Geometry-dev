import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1SndCrossLanding
import IGBlueprint.Lib.N79_1SndLine2Root
import IGBlueprint.Lib.N79_1SndTailRoot
import IGBlueprint.Lib.N79_1SndRayBase
import IGBlueprint.Lib.N79_1SndPinch
import IGBlueprint.Lib.N79_1SndPhiBar
import IGBlueprint.Lib.N36_3Prefix
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N27_5TravelFixed

/-!
`RayCarried` with the reading map: a disc ray of `I` is physically the beginning of the disc ray of the grown cut `J`
from the point which the reading map takes to its start.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory
  Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

/-- The corrected statement: the start of the ray of `J` is tied to the start of the ray of `I` by the reading map. -/
def RayCarriedRead (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ c z δ η ε, DiscOk I (⋃ k : ℤ, ratShift k) (c,z,δ,η,ε) →
    ∀ c' z' δ' η' ε', DiscOk J univ (c',z',δ',η',ε') → Φ z' = z →
      Metric.ball c ε ⊆ Φ '' Metric.ball c' δ' →
      (lineOf p I h true (.inl (c,z,δ,η,ε))).trace ⊆ pt '' Metric.ball c ε ∧
      (lineOf p J (restrictField J.window h) true (.inl (c',z',δ',η',ε'))).trace ⊆ pt '' Metric.ball c' ε' ∧
      (phys I (lineOf p I h true (.inl (c,z,δ,η,ε)))).Prefix
        (phys J (lineOf p J (restrictField J.window h) true (.inl (c',z',δ',η',ε'))))

namespace Carried

/-- the three clauses of a reading which do not speak of the curve -/
def Lifting (I J : AnnularCut) (Φ : ℂ → ℂ) : Prop :=
  ContinuousOn Φ J.openStrip ∧ (∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w) ∧
    Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ))

/-- a continuous logarithm of 1 on the strip which vanishes at the modulus vanishes -/
theorem zero_of_exp_one {J : AnnularCut} (hm : 0 < J.modulus) {g : ℂ → ℂ} (hg : ContinuousOn g J.openStrip)
    (he : ∀ w ∈ J.openStrip, Complex.exp (g w) = 1)
    (hl : Tendsto g (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 0)) : ∀ w ∈ J.openStrip, g w = 0 := by
  have hS : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
  have hconn : IsPreconnected J.openStrip := by
    rw [hS]
    exact ((convex_Ioo (0 : ℝ) J.modulus).linear_preimage Complex.reLm).isPreconnected
  have hturn : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  set f : ℂ → ℂ := fun w => g w / (2 * π * Complex.I) with hf
  have hfc : ContinuousOn f J.openStrip := hg.div_const _
  have hint : ∀ w ∈ J.openStrip, ∃ k : ℤ, (k : ℂ) = f w := by
    intro w hw
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (he w hw)
    refine ⟨k, ?_⟩
    change (k : ℂ) = g w / (2 * π * Complex.I)
    rw [hk, mul_div_cancel_right₀ _ hturn]
  have hconst : ∀ x ∈ J.openStrip, ∀ y ∈ J.openStrip, f x = f y := by
    intro x hx y hy
    have hre : ContinuousOn (fun w => (f w).re) J.openStrip := Complex.continuous_re.comp_continuousOn hfc
    obtain ⟨k, hk⟩ := hint x hx
    obtain ⟨l, hl⟩ := hint y hy
    have key : k = l := by
      by_contra hne
      have hbetween : ∃ t : ℝ, t ∈ uIcc (k : ℝ) l ∧ ∀ n : ℤ, (n : ℝ) ≠ t := by
        refine ⟨((min k l : ℤ) : ℝ) + 1/2, ?_, ?_⟩
        · have hlt : min k l + 1 ≤ max k l := by
            rcases lt_or_gt_of_ne hne with h | h
            · rw [min_eq_left h.le, max_eq_right h.le]; omega
            · rw [min_eq_right h.le, max_eq_left h.le]; omega
          have hlt' : ((min k l : ℤ) : ℝ) + 1 ≤ ((max k l : ℤ) : ℝ) := by exact_mod_cast hlt
          rw [uIcc, mem_Icc]
          push_cast at hlt' ⊢
          constructor <;> linarith
        · intro n hn
          have : (2 * n : ℤ) = 2 * min k l + 1 := by
            have : (2 * (n : ℝ)) = 2 * ((min k l : ℤ) : ℝ) + 1 := by rw [hn]; ring
            exact_mod_cast this
          omega
      obtain ⟨t, ht, hno⟩ := hbetween
      have hxk : (f x).re = k := by rw [← hk]; simp
      have hyl : (f y).re = l := by rw [← hl]; simp
      have himg := (hconn.image _ hre).ordConnected.uIcc_subset (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      rw [hxk, hyl] at himg
      obtain ⟨w, hw, hwt⟩ := himg ht
      obtain ⟨n, hn⟩ := hint w hw
      exact hno n (by rw [← hwt]; change (n : ℝ) = (f w).re; rw [← hn]; simp)
    rw [← hk, ← hl, key]
  have hne : (𝓝[J.openStrip] (J.modulus : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [hS, Complex.closure_preimage_re, closure_Ioo hm.ne]
    simpa using hm.le
  have hlim : Tendsto f (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 0) := by
    have h := hl.div_const (2 * π * Complex.I)
    simpa [hf] using h
  intro w hw
  have hev : f =ᶠ[𝓝[J.openStrip] (J.modulus : ℂ)] fun _ => f w :=
    eventually_nhdsWithin_of_forall fun x hx => hconst x hx w hw
  have h0 : f w = 0 := tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hev)
  exact (div_eq_zero_iff.1 h0).resolve_right hturn

theorem lifting_unique {I J : AnnularCut} {Φ Ψ : ℂ → ℂ} (hI : I.marked) (hJ : J.marked)
    (h1 : Lifting I J Φ) (h2 : Lifting I J Ψ) : EqOn Φ Ψ J.openStrip := by
  intro w hw
  refine sub_eq_zero.1 (zero_of_exp_one (J := J) hJ.2.2.2.1 (g := fun x => Φ x - Ψ x) (h1.1.sub h2.1)
    (fun x hx => ?_) (by simpa using h1.2.2.sub h2.2.2) w hw)
  obtain ⟨ha, ea⟩ := h1.2.1 x hx
  obtain ⟨hb, eb⟩ := h2.2.1 x hx
  obtain ⟨k, hk⟩ := logPoint_fibre hI ha hb (ea.trans eb.symm)
  rw [hk, add_sub_cancel_left, Complex.exp_int_mul_two_pi_mul_I]

/-- the reading keeps the logarithm of the disk coordinate -/
theorem diskLift_read {I J : AnnularCut} {Φ : ℂ → ℂ} (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer)
    (h : Lifting I J Φ) : ∀ w ∈ J.openStrip, I.diskLift (Φ w) = J.diskLift w := by
  obtain ⟨⟨hId, hIe, hIl⟩, -, -, -, -, -, -⟩ := IGBlueprint.QLines.cut_lift hI
  obtain ⟨⟨hJd, hJe, hJl⟩, -, -, -, -, -, -⟩ := IGBlueprint.QLines.cut_lift hJ
  have hm : MapsTo Φ J.openStrip I.openStrip := fun w hw => (h.2.1 w hw).1
  have hlim : Tendsto (fun w => I.diskLift (Φ w)) (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 0) :=
    Tendsto.comp hIl (tendsto_nhdsWithin_iff.2 ⟨h.2.2, eventually_nhdsWithin_of_forall hm⟩)
  intro w hw
  refine sub_eq_zero.1 (zero_of_exp_one (J := J) hJ.2.2.2.1
    (g := fun x => I.diskLift (Φ x) - J.diskLift x)
    ((hId.continuousOn.comp h.1 hm).sub hJd.continuousOn) (fun x hx => ?_)
    (by simpa using hlim.sub hJl) w hw)
  have e1 : Complex.exp (I.diskLift (Φ x)) = I.diskLog (Φ x) := hIe _ (hm hx)
  have e2 : Complex.exp (J.diskLift x) = J.diskLog x := hJe _ hx
  have e3 : I.diskLog (Φ x) = J.diskLog x := by
    unfold AnnularCut.diskLog
    rw [(h.2.1 x hx).2, ho]
  rw [Complex.exp_sub, e1, e2, e3, ← e2, div_self (Complex.exp_ne_zero _)]

/-- an injective holomorphic function is open -/
theorem isOpen_image_univalent {g : ℂ → ℂ} {s t : Set ℂ} (hs : IsOpen s) (hg : DifferentiableOn ℂ g s)
    (hi : InjOn g s) (hto : IsOpen t) (hts : t ⊆ s) : IsOpen (g '' t) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have han := hg.analyticAt (hs.mem_nhds (hts hz))
  rw [← han.hasStrictDerivAt.map_nhds_eq (QuantumZipper.CA.deriv_ne_zero_of_injOn hs hg hi (hts hz))]
  exact image_mem_map (hto.mem_nhds hz)

theorem differentiableOn_inverse {g : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hg : DifferentiableOn ℂ g s)
    (hi : InjOn g s) : DifferentiableOn ℂ (Function.invFunOn g s) (g '' s) := by
  rintro _ ⟨z, hz, rfl⟩
  set h := Function.invFunOn g s with hh
  have hhg : ∀ x ∈ s, h (g x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  have hW : IsOpen (g '' s) := isOpen_image_univalent hs hg hi hs Subset.rfl
  have hc : ContinuousAt h (g z) := by
    rw [ContinuousAt, hhg z hz]
    intro N hN
    rw [mem_map]
    obtain ⟨t, ht, hto, hzt⟩ := _root_.mem_nhds_iff.1 (inter_mem hN (hs.mem_nhds hz))
    have hts : t ⊆ s := fun x hx => (ht hx).2
    refine mem_of_superset ((isOpen_image_univalent hs hg hi hto hts).mem_nhds ⟨z, hzt, rfl⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, hhg x (hts hx)]
    exact (ht hx).1
  have hd : HasDerivAt g (deriv g z) (h (g z)) := by
    rw [hhg z hz]
    exact (hg.differentiableAt (hs.mem_nhds hz)).hasDerivAt
  have hev : ∀ᶠ y in 𝓝 (g z), g (h y) = y := by
    filter_upwards [hW.mem_nhds ⟨z, hz, rfl⟩] with y hy
    exact Function.invFunOn_eq hy
  exact (HasDerivAt.of_local_left_inverse hc hd
    (QuantumZipper.CA.deriv_ne_zero_of_injOn hs hg hi hz) hev).differentiableAt.differentiableWithinAt

/-- the turn of the reading map is the difference of the two turns -/
theorem turn_read {I J : AnnularCut} {Φ : ℂ → ℂ} (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer)
    (h : Lifting I J Φ) (hΦd : DifferentiableOn ℂ Φ J.openStrip) :
    ∀ w ∈ J.openStrip, ArgOf (J.diskTurn w - I.diskTurn (Φ w)) (deriv Φ w) := by
  obtain ⟨⟨hId, -, -⟩, -, -, hIL, -, -, -⟩ := IGBlueprint.QLines.cut_lift hI
  obtain ⟨-, -, -, hJL, -, -, -⟩ := IGBlueprint.QLines.cut_lift hJ
  have hopen : IsOpen J.openStrip := isOpen_Ioo.preimage Complex.continuous_re
  have hIopen : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re
  intro w hw
  have hw' : Φ w ∈ I.openStrip := (h.2.1 w hw).1
  have heq : J.diskLift =ᶠ[𝓝 w] fun x => I.diskLift (Φ x) := by
    filter_upwards [hopen.mem_nhds hw] with x hx
    exact (diskLift_read hI hJ ho h x hx).symm
  have hIat : DifferentiableAt ℂ I.diskLift (Φ w) := hId.differentiableAt (hIopen.mem_nhds hw')
  have hchain : deriv J.diskLift w = deriv I.diskLift (Φ w) * deriv Φ w := by
    rw [heq.deriv_eq]
    exact (hIat.hasDerivAt.comp w (hΦd.differentiableAt (hopen.mem_nhds hw)).hasDerivAt).deriv
  obtain ⟨hA0, hA⟩ := hJL.2 w hw
  obtain ⟨hB0, hB⟩ := hIL.2 (Φ w) hw'
  set A := deriv J.diskLift w with hAd
  set B := deriv I.diskLift (Φ w) with hBd
  set C := deriv Φ w with hCd
  have hC : C = A / B := by
    rw [hchain, mul_div_cancel_left₀ _ hB0]
  have hcis : ∀ x y : ℝ, cis (x - y) = cis x / cis y := by
    intro x y
    unfold cis
    rw [← Complex.exp_sub]
    congr 1
    push_cast
    ring
  refine ⟨by rw [hC]; exact div_ne_zero hA0 hB0, ?_⟩
  calc C = A / B := hC
    _ = ((‖A‖ : ℂ) * cis (J.diskTurn w)) / ((‖B‖ : ℂ) * cis (I.diskTurn (Φ w))) := by rw [← hA, ← hB]
    _ = ((‖A‖ / ‖B‖ : ℝ) : ℂ) * cis (J.diskTurn w - I.diskTurn (Φ w)) := by
      rw [hcis, mul_div_mul_comm, Complex.ofReal_div]
    _ = (‖C‖ : ℂ) * cis (J.diskTurn w - I.diskTurn (Φ w)) := by rw [hC, norm_div]

/-- restriction of a pull back is the pull back to the smaller window -/
theorem restrict_pull {U E V : Window} (hVE : V ≤ E) {τ : ℂ → ℂ} {β : ℂ → ℝ}
    (hd : DifferentiableOn ℂ τ (points E)) (hi : InjOn τ (points E)) (hm : MapsTo τ (points E) (points U))
    (hb : ContinuousOn β (points E)) (φ : Fld U) :
    restrictField V (pullAdd E τ β φ) = pullAdd V τ β φ := by
  rw [← IGBlueprint.Lib.N21_2.pullAdd_id_restrict hVE,
    IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (f := τ) (g := id) (a := β) (b := fun _ => (0 : ℝ))
      hd hi hm hb differentiableOn_id (injOn_id _) hVE continuousOn_const]
  exact IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on _ (fun _ _ => rfl) (fun _ _ => by simp)

/-- **The transport for one pair of discs.** The field of `J` is read on the disc of `I` through the physical point, and
the reading map is the change of coordinate. -/
theorem carried_core (p : PairParameters) (hp : p.good) (h28 : PlaneGraph (.flow p.q 0 0))
    {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer) {Φ : ℂ → ℂ}
    (hΦ : Lifting I J Φ) (c z c' z' : ℂ) (δ η ε δ' η' ε' : ℝ) (h1 : δ < η) (h2 : η < ε)
    (h1' : δ' < η') (h2' : η' < ε') (h3' : 2 * ε' < π) (hz : z ∈ ball c δ) (hz' : z' ∈ ball c' δ')
    (hstr : ball c' ε' ⊆ J.openStrip) (hΦz : Φ z' = z) (hsub : ball c ε ⊆ Φ '' ball c' δ') :
    ∀ᵐ φ ∂J.gaussian p, ∀ h : Fld I.window, restrictField J.window h = φ →
      (I.localRay p true (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h).trace ⊆ pt '' ball c ε ∧
      (J.localRay p true (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z' φ).trace ⊆
        pt '' ball c' ε' ∧
      (phys I (I.localRay p true (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h)).Prefix
        (phys J (J.localRay p true (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z' φ)) := by
  have hk : flowing p.q := hp.1
  have hδ0 : (0 : ℝ) < δ := pos_of_mem_ball hz
  have hδ'0 : (0 : ℝ) < δ' := pos_of_mem_ball hz'
  have h0d : (0 : ℂ) ∈ ball (c - z) δ := by
    rw [mem_ball, dist_eq_norm, zero_sub, neg_sub, ← dist_eq_norm]
    exact mem_ball.1 hz
  have h0d' : (0 : ℂ) ∈ ball (c' - z') δ' := by
    rw [mem_ball, dist_eq_norm, zero_sub, neg_sub, ← dist_eq_norm]
    exact mem_ball.1 hz'
  have hadd : ∀ (a b u : ℂ) (r : ℝ), u ∈ ball (a - b) r ↔ u + b ∈ ball a r := by
    intro a b u r
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, sub_sub_eq_add_sub]
  have rI := rayFacts_marked p I hI
  have rJ := rayFacts_marked p J hJ
  set LI : ℂ → ℂ := fun w => value (I.logPoint w) with hLId
  set LJ : ℂ → ℂ := fun w => value (J.logPoint w) with hLJd
  have hmap : MapsTo (fun y => y + z') (ball (c' - z') ε') J.openStrip := fun y hy =>
    hstr ((hadd c' z' y _).1 hy)
  set g : ℂ → ℂ := fun y => Φ (y + z') - z with hgd0
  have hR := IGBlueprint.QGrow.read_facts I J Φ hI hJ ho hΦ.1 hΦ.2.1
  have hΦd : DifferentiableOn ℂ Φ J.openStrip := hR.differentiableOn
  have hgd : DifferentiableOn ℂ g (ball (c' - z') ε') :=
    (hΦd.comp (differentiableOn_id.add_const z') hmap).sub_const z
  have hgi : InjOn g (ball (c' - z') ε') := fun a ha b hb e =>
    add_right_cancel (hR.injOn (hmap ha) (hmap hb) (sub_left_injective e))
  have hg0 : g 0 = 0 := by simp [g, hΦz]
  have hLg : ∀ y ∈ ball (c' - z') ε', LI (g y + z) = LJ (y + z') := by
    intro y hy
    simp only [g, LI, LJ, sub_add_cancel]
    rw [(hΦ.2.1 _ (hmap hy)).2]
  have hgI : ∀ y ∈ ball (c' - z') ε', g y + z ∈ I.openStrip := by
    intro y hy
    simp only [g, sub_add_cancel]
    exact (hΦ.2.1 _ (hmap hy)).1
  have hinjJ : InjOn (fun y => LJ (y + z')) (ball (c' - z') ε') := by
    intro a ha b hb e
    refine add_right_cancel (b := z') (rJ.inj _ (hmap ha) _ (hmap hb) e ?_)
    have h4 := (Complex.abs_im_le_norm ((a + z') - (b + z'))).trans_lt
      (show ‖(a + z') - (b + z')‖ < 2 * ε' by
        rw [add_sub_add_right_eq_sub, ← dist_eq_norm, two_mul]
        exact (dist_triangle_right a b (c' - z')).trans_lt (add_lt_add (mem_ball.1 ha) (mem_ball.1 hb)))
    rw [Complex.sub_im] at h4
    unfold fullTurn
    linarith [Real.pi_pos]
  -- the images of the discs
  have hsmall : ∀ r : ℝ, r ≤ ε' → ball (c' - z') r ⊆ ball (c' - z') ε' := fun r hr => ball_subset_ball hr
  have hop : ∀ r : ℝ, r ≤ ε' → IsOpen (g '' ball (c' - z') r) := fun r hr =>
    isOpen_image_univalent isOpen_ball hgd hgi isOpen_ball (hsmall r hr)
  have hpts : ∀ r : ℝ, r ≤ ε' → points (win (g '' ball (c' - z') r)) = g '' ball (c' - z') r := fun r hr =>
    (hop r hr).interior_eq
  set GB : Set ℂ := g '' ball (c' - z') ε' with hGB
  have hfar : Disjoint GB (ball (-z - 2) 1) := by
    refine disjoint_left.2 fun u hu h5 => ?_
    obtain ⟨y, hy, rfl⟩ := hu
    have h6 := (hgI y hy).1
    rw [mem_ball, dist_eq_norm] at h5
    have h7 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h5)).2
    simp only [Complex.sub_re, Complex.neg_re, Complex.re_ofNat] at h7
    rw [Complex.add_re] at h6
    linarith
  have hZB : ∀ V : Window, points V ⊆ GB → LQGMetric.ZBAdmissible V := fun V hV =>
    IGBlueprint.Lib.N22_1.zbAdmissible_of_disjoint_ball one_pos (hfar.mono_left hV)
  have hdisc : ball (c - z) ε ⊆ g '' ball (c' - z') δ' := by
    intro u hu
    obtain ⟨t, ht, hte⟩ := hsub ((hadd c z u _).1 hu)
    refine ⟨t - z', (hadd c' z' _ _).2 (by rwa [sub_add_cancel]), ?_⟩
    simp only [g, sub_add_cancel, hte, add_sub_cancel_right]
  have hdε : ball (c - z) ε ⊆ GB :=
    hdisc.trans (image_mono (ball_subset_ball (h1'.trans h2').le))
  -- the disk of `I` in the physical plane of `J`
  set d : ℝ := pathAngle p true * chi p.q with hdd
  set g1I : ℂ → ℝ := fun w => -AnnularCut.γ p * (I.diskLift w).im - chi p.q * I.diskTurn w with hg1I
  set g1J : ℂ → ℝ := fun w => -AnnularCut.γ p * (J.diskLift w).im - chi p.q * J.diskTurn w with hg1J
  set τ : ℂ → ℂ := fun u => LI (u + z) with hτd0
  set β : ℂ → ℝ := fun u => g1I (u + z) + d with hβd0
  have hGBI : ∀ u ∈ GB, u + z ∈ I.openStrip := by
    rintro _ ⟨y, hy, rfl⟩
    exact hgI y hy
  have hτm : MapsTo τ GB (points J.window) := by
    rintro _ ⟨y, hy, rfl⟩
    change LI (g y + z) ∈ points J.window
    rw [hLg y hy]
    exact rJ.maps (hmap hy)
  have hτd : DifferentiableOn ℂ τ GB := rI.diff.comp (differentiableOn_id.add_const z) hGBI
  have hτi : InjOn τ GB := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    change LI (g a + z) = LI (g b + z) at e
    rw [hLg a ha, hLg b hb] at e
    rw [hinjJ ha hb e]
  have hβh : Harmonic GB β := by
    intro u hu
    have h4 : InnerProductSpace.HarmonicAt g1I (u + z) := rI.angle _ (hGBI u hu)
    have h5 : InnerProductSpace.HarmonicAt (fun v => g1I (v + z)) u :=
      IGBlueprint.Lib.N4_1.harmonicAt_comp (f := fun v => v + z) h4 (analyticAt_id.add analyticAt_const)
    have h6 : InnerProductSpace.HarmonicAt (fun _ : ℂ => d) u :=
      ⟨contDiffAt_const, Eventually.of_forall fun _ => by simp⟩
    exact h5.add h6
  have hβc : ContinuousOn β GB := fun u hu => (hβh u hu).1.continuousAt.continuousWithinAt
  -- the reading map as a chart
  set f : ℂ → ℂ := Function.invFunOn g (ball (c' - z') ε') with hf
  have hfg : ∀ u ∈ ball (c' - z') ε', f (g u) = u := fun u hu => hgi.leftInvOn_invFunOn hu
  set a : ℂ → ℝ := fun y => J.diskTurn (y + z') - I.diskTurn (Φ (y + z')) with haa
  set DW : Window := win GB with hDd
  have hpD : points DW = GB := hpts ε' le_rfl
  set Vs : Window := around (win (ball c' δ')) z' with hVs
  set Os : Window := around (win (ball c' η')) z' with hOs
  set Us : Window := around (win (ball c' ε')) z' with hUs
  set Vd : Window := around (win (ball c δ)) z with hVd0
  set Od : Window := around (win (ball c η)) z with hOd0
  set Ud : Window := around (win (ball c ε)) z with hUd0
  have hpVs : points Vs = ball (c' - z') δ' := by
    rw [hVs, IGBlueprint.Lib.N79_1.around_disc, IGBlueprint.Lib.N79_1.points_disc]
  have hpOs : points Os = ball (c' - z') η' := by
    rw [hOs, IGBlueprint.Lib.N79_1.around_disc, IGBlueprint.Lib.N79_1.points_disc]
  have hpUs : points Us = ball (c' - z') ε' := by
    rw [hUs, IGBlueprint.Lib.N79_1.around_disc, IGBlueprint.Lib.N79_1.points_disc]
  have hpVd : points Vd = ball (c - z) δ := by
    rw [hVd0, IGBlueprint.Lib.N79_1.around_disc, IGBlueprint.Lib.N79_1.points_disc]
  have hpOd : points Od = ball (c - z) η := by
    rw [hOd0, IGBlueprint.Lib.N79_1.around_disc, IGBlueprint.Lib.N79_1.points_disc]
  have hpUd : points Ud = ball (c - z) ε := by
    rw [hUd0, IGBlueprint.Lib.N79_1.around_disc, IGBlueprint.Lib.N79_1.points_disc]
  have hfD : MapsTo f (points DW) (points Us) := by
    rw [hpD, hpUs]
    rintro _ ⟨u, hu, rfl⟩
    rw [hfg u hu]; exact hu
  have hfdiff : DifferentiableOn ℂ f (points DW) := by
    rw [hpD]; exact differentiableOn_inverse isOpen_ball hgd hgi
  have hgdU : DifferentiableOn ℂ g (points Us) := by rw [hpUs]; exact hgd
  have h0U : (0 : ℂ) ∈ ball (c' - z') ε' := hsmall δ' (h1'.trans h2').le h0d'
  have hf0 : f 0 = 0 := by
    have := hfg 0 h0U
    rwa [hg0] at this
  have hbij : BijOn f (points DW) (points Us) := by
    refine ⟨hfD, fun x hx y hy e => ?_, fun u hu => ?_⟩
    · rw [hpD] at hx hy
      rw [← Function.invFunOn_eq hx, ← Function.invFunOn_eq hy]
      exact congrArg g e
    · rw [hpUs] at hu
      exact ⟨g u, hpD ▸ mem_image_of_mem g hu, hfg u hu⟩
  have hinv : InvOn g f (points DW) (points Us) := by
    refine ⟨fun y hy => ?_, fun u hu => ?_⟩
    · rw [hpD] at hy; exact Function.invFunOn_eq hy
    · rw [hpUs] at hu; exact hfg u hu
  have hac : ContinuousOn a (ball (c' - z') ε') := by
    obtain ⟨-, -, -, hIL, -, -, -⟩ := IGBlueprint.QLines.cut_lift hI
    obtain ⟨-, -, -, hJL, -, -, -⟩ := IGBlueprint.QLines.cut_lift hJ
    exact (hJL.1.comp (continuous_add_const z').continuousOn hmap).sub
      (hIL.1.comp (hΦ.1.comp (continuous_add_const z').continuousOn hmap) fun y hy =>
        (hΦ.2.1 _ (hmap hy)).1)
  have hLift : Lift (points Us) g a := by
    rw [hpUs]
    refine ⟨hac, fun u hu => ?_⟩
    have e : deriv g u = deriv Φ (u + z') := by
      simp only [g, deriv_sub_const]
      exact deriv_comp_add_const Φ z' u
    rw [e]
    exact turn_read hI hJ ho hΦ hΦd _ (hmap hu)
  have hDne : (0 : ℂ) ∈ GB := ⟨0, h0U, hg0⟩
  have hDp : properData DW (fun w => chi p.q * a (f w)) := by
    refine ⟨⟨⟨0, hpD ▸ hDne⟩, hZB DW hpD.le⟩, ?_, hpD ▸ hDne, ?_,
      IGBlueprint.Lib.N79_1.harmonic_chart_mean p.q hfdiff hfD hgdU hLift⟩
    · rw [hpD]
      exact ((convex_ball _ _).isConnected ⟨0, h0U⟩).image g hgd.continuousOn
    · intro htop
      have h10 : (-z - 2 : ℂ) ∈ points DW := by rw [htop]; trivial
      rw [hpD] at h10
      exact disjoint_left.1 hfar h10 (mem_ball_self one_pos)
  have hUp : properData Us (fun _ => 0) := by
    rw [hUs, IGBlueprint.Lib.N79_1.around_disc]; exact IGBlueprint.Lib.N79_1.disc_properData h0U
  have hV : exitWindow Vs Us := by
    rw [hVs, hUs, IGBlueprint.Lib.N79_1.around_disc, IGBlueprint.Lib.N79_1.around_disc]
    exact IGBlueprint.Lib.N79_1.disc_exitWindow h0d' (h1'.trans h2')
  have hO : Os ≤ Us := by
    intro u hu
    change u ∈ points _ at hu ⊢
    rw [hpOs] at hu; rw [hpUs]; exact hsmall η' h2'.le hu
  -- the two windows between the images
  set r1 : ℝ := η' + (ε' - η') / 3 with hr1
  set r2 : ℝ := η' + 2 * ((ε' - η') / 3) with hr2
  have hr1a : η' < r1 := by rw [hr1]; linarith
  have hr12 : r1 < r2 := by rw [hr1, hr2]; linarith
  have hr2e : r2 < ε' := by rw [hr2]; linarith
  have hpE := hpts η' h2'.le
  have hpE1 := hpts r1 (hr12.trans hr2e).le
  have hpE2 := hpts r2 hr2e.le
  have hcomp : ∀ r t : ℝ, 0 < r → r < t → t ≤ ε' →
      insideCompactly (win (g '' ball (c' - z') r)) (win (g '' ball (c' - z') t)) := by
    intro r t hr hrt htε
    have hcl : closedBall (c' - z') r ⊆ ball (c' - z') ε' := closedBall_subset_ball (hrt.trans_le htε)
    have hK : IsCompact (g '' closedBall (c' - z') r) :=
      (isCompact_closedBall _ _).image_of_continuousOn (hgd.continuousOn.mono hcl)
    have hsub' : closure (g '' ball (c' - z') r) ⊆ g '' closedBall (c' - z') r :=
      closure_minimal (image_mono ball_subset_closedBall) hK.isClosed
    unfold insideCompactly
    rw [hpts r (hrt.le.trans htε), hpts t htε]
    exact ⟨hK.of_isClosed_subset isClosed_closure hsub', hsub'.trans (image_mono (closedBall_subset_ball hrt))⟩
  have hη'0 : (0 : ℝ) < η' := hδ'0.trans h1'
  set E : Window := win (g '' ball (c' - z') η') with hEd
  set E1 : Window := win (g '' ball (c' - z') r1) with hE1d
  set E2 : Window := win (g '' ball (c' - z') r2) with hE2d
  have hE2GB : points E2 ⊆ GB := by rw [hpE2]; exact image_mono (hsmall r2 hr2e.le)
  have hEGB : points E ⊆ GB := by rw [hpE]; exact image_mono (hsmall η' h2'.le)
  have hEO : points E = g '' points Os := by rw [hpOs]; exact hpE
  have hED : E2 ≤ DW := by
    intro y hy
    change y ∈ points _ at hy ⊢
    rw [hpD]; exact hE2GB hy
  have hne : (points E1).Nonempty := by
    rw [hpE1]; exact ⟨0, 0, ball_subset_ball (h1'.le.trans hr1a.le) h0d', hg0⟩
  have hdc : closedBall (c - z) δ ⊆ ball (c - z) ε := closedBall_subset_ball (h1.trans h2)
  have hVd : exitWindow Vd DW := by
    refine ⟨by rw [hpVd]; exact h0d, ?_, ?_⟩
    · rw [hpVd]; exact (convex_ball _ _).isConnected ⟨0, h0d⟩
    · unfold insideCompactly
      rw [hpVd, closure_ball _ hδ0.ne', hpD]
      exact ⟨isCompact_closedBall _ _, hdc.trans hdε⟩
  have hVdB : points Vd ⊆ g '' points Vs := by
    rw [hpVd, hpVs]; exact (ball_subset_ball (h1.trans h2).le).trans hdisc
  have hOdE : Od ≤ E := by
    intro y hy
    change y ∈ points _ at hy ⊢
    rw [hpOd] at hy; rw [hpE]
    exact image_mono (ball_subset_ball h1'.le) (hdisc (ball_subset_ball h2.le hy))
  -- the ray functions
  have hexS : ∃ F, AnnularCut.RayVersion p (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z' F := by
    obtain ⟨F, hF, -, hae⟩ := IGBlueprint.Lib.N79_1.ray_member_of_planeGraph p.q hk h28 c' z' hz' h1' h2'
    exact ⟨F, hF, hae⟩
  have hexD : ∃ F, AnnularCut.RayVersion p (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z F := by
    obtain ⟨F, hF, -, hae⟩ := IGBlueprint.Lib.N79_1.ray_member_of_planeGraph p.q hk h28 c z hz h1 h2
    exact ⟨F, hF, hae⟩
  set Fs := Classical.epsilon (AnnularCut.RayVersion p (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z')
    with hFsd
  set Fd := Classical.epsilon (AnnularCut.RayVersion p (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z)
    with hFdd
  have hFsS : AnnularCut.RayVersion p (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z' Fs :=
    Classical.epsilon_spec hexS
  have hFdS : AnnularCut.RayVersion p (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z Fd :=
    Classical.epsilon_spec hexD
  have h0Ud : (0 : ℂ) ∈ ball (c - z) ε := ball_subset_ball (h1.trans h2).le h0d
  have hUd : properData Ud (fun _ => 0) := by
    rw [hUd0, IGBlueprint.Lib.N79_1.around_disc]; exact IGBlueprint.Lib.N79_1.disc_properData h0Ud
  have hVUd : exitWindow Vd Ud := by
    rw [hVd0, hUd0, IGBlueprint.Lib.N79_1.around_disc, IGBlueprint.Lib.N79_1.around_disc]
    exact IGBlueprint.Lib.N79_1.disc_exitWindow h0d (h1.trans h2)
  have hFdW : ∀ᵐ x ∂exitJoint (.flow p.q 0 0) (fun w => chi p.q * a (f w)) Vd DW,
      Fd (restrictField Od x.2) = x.1.exitPath Vd := by
    have hgood : (Seed.flow p.q 0 0).good := IGBlueprint.Lib.PlaneTurn.flow_good hk
    have hVO : insideCompactly Vd Od := by
      rw [hVd0, hOd0, IGBlueprint.Lib.N79_1.around_disc, IGBlueprint.Lib.N79_1.around_disc]
      exact IGBlueprint.Lib.N79_1.disc_compactly _ hδ0 h1
    have hOU : insideCompactly Od Ud := by
      rw [hOd0, hUd0, IGBlueprint.Lib.N79_1.around_disc, IGBlueprint.Lib.N79_1.around_disc]
      exact IGBlueprint.Lib.N79_1.disc_compactly _ (hδ0.trans h1) h2
    have hOD : insideCompactly Od DW := by
      unfold insideCompactly
      rw [hpOd, closure_ball _ (hδ0.trans h1).ne', hpD]
      exact ⟨isCompact_closedBall _ _, (closedBall_subset_ball h2).trans hdε⟩
    exact IGBlueprint.Lib.N79_1.ray_window hgood (m' := fun w => chi p.q * a (f w)) hUd hDp hVUd hVO hOU hOD
      (fun A hA hVA => ((IGBlueprint.n22_1 _ _ _ hgood hUd).1 _ hVUd |>.2.2 A hA hVA).2 h28) hFdS.1 hFdS.2
  -- the two transports
  have haff : ∀ (a : ℂ) (r : ℝ), 0 < r → BijOn (fun w => a + (r : ℂ) * w) IGBlueprint.D (ball a r) := by
    intro a r hr
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hn : ∀ w : ℂ, ‖(r : ℂ) * w‖ = r * ‖w‖ := fun w => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine ⟨fun w hw => ?_, fun u _ v _ e => mul_left_cancel₀ hr' (add_left_cancel e), fun y hy => ?_⟩
    · have h4 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
      exact mul_lt_of_lt_one_right hr h4
    · have h4 : (r : ℂ) * ((y - a) / r) = y - a := mul_div_cancel₀ _ hr'
      refine ⟨(y - a) / r, mem_ball_zero_iff.2 ?_, by simp [h4]⟩
      have h5 := hn ((y - a) / r)
      rw [h4, ← dist_eq_norm] at h5
      have h6 := mem_ball.1 hy
      rw [h5] at h6
      exact (mul_lt_iff_lt_one_right hr).1 h6
  have haffd : ∀ (a : ℂ) (r : ℝ), DifferentiableOn ℂ (fun w => a + (r : ℂ) * w) IGBlueprint.D :=
    fun a r => ((differentiable_id.const_mul _).const_add _).differentiableOn
  have hε'0 : (0 : ℝ) < ε' := hδ'0.trans (h1'.trans h2')
  have hε0 : (0 : ℝ) < ε := hδ0.trans (h1.trans h2)
  have hsD : scDomain DW := IGBlueprint.Lib.N27_1.Q025.Items.Transfer.scDomain_of_disk
    (fun w => g ((c' - z') + (ε' : ℂ) * w)) (hpD ▸ hgi.bijOn_image.comp (haff _ _ hε'0))
    (hgd.comp (haffd _ _) (haff _ _ hε'0).mapsTo)
  have hsU : scDomain Us := IGBlueprint.Lib.N27_1.Q025.Items.Transfer.scDomain_of_disk
    (fun w => (c' - z') + (ε' : ℂ) * w) (hpUs ▸ haff _ _ hε'0) (haffd _ _)
  have hsW : scDomain Ud := IGBlueprint.Lib.N27_1.Q025.Items.Transfer.scDomain_of_disk
    (fun w => (c - z) + (ε : ℂ) * w) (hpUd ▸ haff _ _ hε0) (haffd _ _)
  have hcore := IGBlueprint.Lib.N79_1.ray_transport_core (k := p.q) hk (V := Vs) (U := Us) (D := DW) (O := Os)
    (Od := Od) (Vd := Vd) (E := E) (E'' := E1) (E' := E2) (N := J.window) (f := f) (g := g) (a := a)
    (M := J.physicalMean p) (β := β) (τ := τ) hsD hsU hf0 hfdiff hgdU hbij hinv hLift hDp hUp hV hO hEO hVd hVdB
    hOdE (hcomp η' r1 hη'0 hr1a (hr12.trans hr2e).le) (hcomp r1 r2 (hη'0.trans hr1a) hr12 hr2e.le) hED hne
    (hZB E2 hE2GB) rJ.admissible rJ.mean (hτd.mono hE2GB) (hτi.mono hE2GB) (hτm.mono_left hE2GB)
    (fun u hu => hβh u (hE2GB hu)) (Fs := Fs) (Fd := Fd) hFsS.2 hFdW
  -- the second transport, with no change of coordinate, keeps the ray of `I` in its disc
  set s1 : ℝ := η + (ε - η) / 3 with hs1
  set s2 : ℝ := η + 2 * ((ε - η) / 3) with hs2
  have hs1a : η < s1 := by rw [hs1]; linarith
  have hs12 : s1 < s2 := by rw [hs1, hs2]; linarith
  have hs2e : s2 < ε := by rw [hs2]; linarith
  have hη0 : (0 : ℝ) < η := hδ0.trans h1
  set W1 : Window := win (ball (c - z) s1) with hW1
  set W2 : Window := win (ball (c - z) s2) with hW2
  have hpW1 : points W1 = ball (c - z) s1 := IGBlueprint.Lib.N79_1.points_disc _ _
  have hpW2 : points W2 = ball (c - z) s2 := IGBlueprint.Lib.N79_1.points_disc _ _
  have hW2GB : points W2 ⊆ GB := by rw [hpW2]; exact (ball_subset_ball hs2e.le).trans hdε
  have hOdGB : points Od ⊆ GB := by rw [hpOd]; exact (ball_subset_ball h2.le).trans hdε
  have hzero : (fun w : ℂ => chi p.q * (fun _ : ℂ => (0 : ℝ)) (id w)) = fun _ => 0 := by
    funext w; simp
  have hcore2 := IGBlueprint.Lib.N79_1.ray_transport_core (k := p.q) hk (V := Vd) (U := Ud) (D := Ud) (O := Od)
    (Od := Od) (Vd := Vd) (E := Od) (E'' := W1) (E' := W2) (N := J.window) (f := id) (g := id)
    (a := fun _ => 0) (M := J.physicalMean p) (β := β) (τ := τ) hsW hsW rfl differentiableOn_id
    differentiableOn_id (bijOn_id _) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    ⟨continuousOn_const, fun u _ => by
      refine ⟨by simp, ?_⟩
      simp [cis]⟩
    (by rw [hzero]; exact hUd) hUd hVUd
    (by
      intro u hu
      change u ∈ points _ at hu ⊢
      rw [hpOd] at hu; rw [hpUd]; exact ball_subset_ball h2.le hu)
    (image_id _).symm hVUd (image_id _).symm.subset le_rfl
    (by
      unfold insideCompactly
      rw [hpOd, hpW1, closure_ball _ hη0.ne']
      exact ⟨isCompact_closedBall _ _, closedBall_subset_ball hs1a⟩)
    (by
      unfold insideCompactly
      rw [hpW1, hpW2, closure_ball _ (hη0.trans hs1a).ne']
      exact ⟨isCompact_closedBall _ _, closedBall_subset_ball hs12⟩)
    (by
      intro y hy
      change y ∈ points _ at hy ⊢
      rw [hpW2] at hy; rw [hpUd]; exact ball_subset_ball hs2e.le hy)
    (by rw [hpW1]; exact ⟨0, ball_subset_ball (h1.le.trans hs1a.le) h0d⟩)
    (hZB W2 hW2GB) rJ.admissible rJ.mean (hτd.mono hW2GB) (hτi.mono hW2GB) (hτm.mono_left hW2GB)
    (fun u hu => hβh u (hW2GB hu)) (Fs := Fd) (Fd := Fd) hFdS.2
    (by rw [hzero]; exact hFdS.2)
  filter_upwards [hcore, hcore2] with φ hφ hφ2 h hh
  obtain ⟨R, hRc, hRm, hRs, σ, hσ, hRd⟩ := hφ
  obtain ⟨R', hR'c, hR'm, hR's, -⟩ := hφ2
  obtain ⟨⟨hId, -, -⟩, -, -, hIL, -, -, -⟩ := IGBlueprint.QLines.cut_lift hI
  obtain ⟨⟨hJd, -, -⟩, -, -, hJL, -, -, -⟩ := IGBlueprint.QLines.cut_lift hJ
  have hg1Ic : ContinuousOn g1I I.openStrip :=
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hId.continuousOn)).sub
      (continuousOn_const.mul hIL.1)
  have hg1Jc : ContinuousOn g1J J.openStrip :=
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hJd.continuousOn)).sub
      (continuousOn_const.mul hJL.1)
  have hwin : J.window ≤ I.window := by
    intro x hx
    change x ∈ points _ at hx ⊢
    have hxJ : pt x ∈ J.region := by
      have : x ∈ pt ⁻¹' J.region := interior_subset hx
      exact this
    have hext : Extended J.map (pt '' AnnularCut.ring J.modulus) J.region := hJ.2.2.2.2.1
    obtain ⟨y, ⟨ζ, hζ, rfl⟩, hye⟩ := hext.1.2.2.1.surjOn hxJ
    have hζ0 : ζ ≠ 0 := by
      intro h0
      have := hζ.1
      rw [h0, norm_zero] at this
      exact absurd this (not_lt.2 (Real.exp_pos _).le)
    set w : ℂ := Complex.log ζ + (J.modulus : ℂ) with hw
    have hwS : w ∈ J.openStrip := by
      have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
      have e : w.re = Real.log ‖ζ‖ + J.modulus := by simp [hw, Complex.log_re]
      have h4 := (Real.lt_log_iff_exp_lt hn).2 hζ.1
      have h5 := Real.log_neg hn hζ.2
      change w.re ∈ Ioo 0 J.modulus
      rw [e]
      exact ⟨by linarith, by linarith⟩
    have hwe : J.logPoint w = pt x := by
      unfold AnnularCut.logPoint
      rw [hw, add_sub_cancel_right, Complex.exp_log hζ0]
      exact hye
    have h4 : value (I.logPoint (Φ w)) ∈ points I.window := rI.maps (hΦ.2.1 w hwS).1
    rw [(hΦ.2.1 w hwS).2, hwe] at h4
    exact h4
  have hηη : ball c' η' ⊆ J.openStrip := (ball_subset_ball h2'.le).trans hstr
  have hcηI : ball c η ⊆ I.openStrip := by
    intro x hx
    have h4 := hGBI (x - z) (hdε ((hadd c z _ _).2 (by rw [sub_add_cancel]; exact ball_subset_ball h2.le hx)))
    rwa [sub_add_cancel] at h4
  have hOdη : MapsTo (fun w => w + z) (points Od) (ball c η) := by
    intro y hy
    rw [hpOd] at hy; exact (hadd c z y _).1 hy
  have hOsη : MapsTo (fun w => w + z') (points Os) (ball c' η') := by
    intro y hy
    rw [hpOs] at hy; exact (hadd c' z' y _).1 hy
  have hsh : ∀ (b : ℂ) (S : Set ℂ), DifferentiableOn ℂ (fun w => w + b) S := fun b S =>
    (differentiable_id.add_const b).differentiableOn
  have hshi : ∀ (b : ℂ) (S : Set ℂ), InjOn (fun w => w + b) S := fun b S u _ v _ e => add_right_cancel e
  -- the field of `I` at its start
  have hx1 : moveField Od z d (I.angularField p h (win (ball c η))) = pullAdd Od τ β φ := by
    have hp0 : points (win (ball c η)) = ball c η := IGBlueprint.Lib.N79_1.points_disc _ _
    have hLd : DifferentiableOn ℂ LI (points (win (ball c η))) := by rw [hp0]; exact rI.diff.mono hcηI
    have hLi : InjOn LI (points (win (ball c η))) := by
      rw [hp0]
      intro x hx y hy e
      have hm : ∀ v ∈ ball c η, v - z ∈ GB := fun v hv =>
        hdε ((hadd c z _ _).2 (by rw [sub_add_cancel]; exact ball_subset_ball h2.le hv))
      have h4 : τ (x - z) = τ (y - z) := by simpa only [τ, sub_add_cancel] using e
      exact sub_left_injective (hτi (hm x hx) (hm y hy) h4)
    have hLm : MapsTo LI (points (win (ball c η))) (points I.window) := by
      rw [hp0]; exact rI.maps.mono_left hcηI
    have e1 : I.angularField p h (win (ball c η)) = pullAdd (win (ball c η)) LI g1I h := rfl
    have hsm : MapsTo (fun w => w + z) (points Od) (points (win (ball c η))) := by rw [hp0]; exact hOdη
    unfold moveField
    rw [e1, IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (f := LI) (g := fun w => w + z) (a := g1I)
      (b := fun _ => d) hLd hLi hLm (hg1Ic.mono (by rw [hp0]; exact hcηI)) (hsh _ _) (hshi _ _) hsm
      continuousOn_const, ← hh]
    have hcomp1 : DifferentiableOn ℂ (LI ∘ fun w => w + z) (points Od) := hLd.comp (hsh _ _) hsm
    have hcomp2 : InjOn (LI ∘ fun w => w + z) (points Od) := hLi.comp (hshi _ _) hsm
    have hcomp3 : MapsTo (LI ∘ fun w => w + z) (points Od) (points J.window) :=
      fun u hu => hτm (hOdGB hu)
    exact (IGBlueprint.Lib.N27_5.pullAdd_restrict_left hwin hcomp1 hcomp2 hcomp3
      (hβc.mono hOdGB) h).symm
  -- the field of `J` at its start is the field of `I` read through `g`
  have hx2 : moveField Os z' d (J.angularField p φ (win (ball c' η'))) =
      coordField Os g a (chi p.q) (pullAdd E τ β φ) := by
    have hp0 : points (win (ball c' η')) = ball c' η' := IGBlueprint.Lib.N79_1.points_disc _ _
    have hLd : DifferentiableOn ℂ LJ (points (win (ball c' η'))) := by rw [hp0]; exact rJ.diff.mono hηη
    have hLi : InjOn LJ (points (win (ball c' η'))) := by
      rw [hp0]
      intro x hx y hy e
      have hm : ∀ v ∈ ball c' η', v - z' ∈ ball (c' - z') ε' := fun v hv =>
        (hadd c' z' _ _).2 (by rw [sub_add_cancel]; exact ball_subset_ball h2'.le hv)
      have h4 : (fun w => LJ (w + z')) (x - z') = (fun w => LJ (w + z')) (y - z') := by
        simpa only [sub_add_cancel] using e
      exact sub_left_injective (hinjJ (hm x hx) (hm y hy) h4)
    have hLm : MapsTo LJ (points (win (ball c' η'))) (points J.window) := by
      rw [hp0]; exact rJ.maps.mono_left hηη
    have e1 : J.angularField p φ (win (ball c' η')) = pullAdd (win (ball c' η')) LJ g1J φ := rfl
    have hsm : MapsTo (fun w => w + z') (points Os) (points (win (ball c' η'))) := by rw [hp0]; exact hOsη
    have hgm : MapsTo g (points Os) (points E) := by
      intro u hu
      rw [hpOs] at hu; rw [hpE]; exact ⟨u, hu, rfl⟩
    have hac' : ContinuousOn (fun y => -chi p.q * a y) (points Os) :=
      continuousOn_const.mul (hac.mono (by rw [hpOs]; exact hsmall η' h2'.le))
    unfold moveField coordField
    rw [e1, IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (f := LJ) (g := fun w => w + z') (a := g1J)
        (b := fun _ => d) hLd hLi hLm (hg1Jc.mono (by rw [hp0]; exact hηη)) (hsh _ _) (hshi _ _) hsm
        continuousOn_const,
      IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (f := τ) (g := g) (a := β) (hτd.mono hEGB) (hτi.mono hEGB)
        (hτm.mono_left hEGB) (hβc.mono hEGB) (hgdU.mono hO) (hgi.mono (hpOs ▸ hsmall η' h2'.le)) hgm hac' φ]
    refine IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on _ (fun y hy => ?_) (fun y hy => ?_)
    · have hy' : y ∈ ball (c' - z') ε' := by rw [hpOs] at hy; exact hsmall η' h2'.le hy
      exact (hLg y hy').symm
    · have hy' : y ∈ ball (c' - z') ε' := by rw [hpOs] at hy; exact hsmall η' h2'.le hy
      have h4 := diskLift_read hI hJ ho hΦ _ (hmap hy')
      change g1J (y + z') + d = g1I (g y + z) + d + -chi p.q * a y
      have e : g y + z = Φ (y + z') := by simp only [g, sub_add_cancel]
      rw [e]
      simp only [g1I, g1J, a, h4]
      ring
  -- the ray of `I`
  have hψ : restrictField Od (pullAdd E τ β φ) = pullAdd Od τ β φ :=
    restrict_pull hOdE (hτd.mono hEGB) (hτi.mono hEGB) (hτm.mono_left hEGB) (hβc.mono hEGB) φ
  have hψ2 : coordField Od id (fun _ => 0) (chi p.q) (pullAdd Od τ β φ) = pullAdd Od τ β φ := by
    have e : (fun w : ℂ => -chi p.q * (fun _ : ℂ => (0 : ℝ)) w) = fun _ => 0 := by funext w; simp
    unfold coordField
    rw [e, IGBlueprint.Lib.N21_2.pullAdd_id_restrict le_rfl]
    exact restrict_pull le_rfl (hτd.mono hOdGB) (hτi.mono hOdGB) (hτm.mono_left hOdGB) (hβc.mono hOdGB) φ
  have hIray : I.localRay p true (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h =
      (Fd (pullAdd Od τ β φ)).map (translate z) := by
    change (Fd (moveField Od z d (I.angularField p h (win (ball c η))))).map (translate z) = _
    rw [hx1]
  have hJray : J.localRay p true (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z' φ =
      Curve.ofFun fun u => pt (R u + z') := by
    change (Fs (moveField Os z' d (J.angularField p φ (win (ball c' η'))))).map (translate z') = _
    rw [hx2, hRs]
    exact IGBlueprint.Lib.N79_1.map_ofFun_pt hRc (mapsTo_univ R unitInterval)
      (continuous_add_const z').continuousOn
  have hmul : MapsTo (fun u : ℝ => σ * u) unitInterval unitInterval := fun u hu =>
    ⟨mul_nonneg hσ.1.le hu.1, by nlinarith [hσ.1.le, hσ.2, hu.1, hu.2]⟩
  have hRm' : ∀ u ∈ unitInterval, R u ∈ closedBall (c' - z') δ' := by
    intro u hu
    have h4 := hRm hu
    rwa [hpVs, closure_ball _ hδ'0.ne'] at h4
  have hRJ : ∀ u ∈ unitInterval, R u + z' ∈ closedBall c' δ' := by
    intro u hu
    have h4 := hRm' u hu
    rw [mem_closedBall, dist_eq_norm, sub_sub_eq_add_sub] at h4
    rwa [mem_closedBall, dist_eq_norm]
  have hRS : ∀ u ∈ unitInterval, R u + z' ∈ J.openStrip := fun u hu =>
    hstr (closedBall_subset_ball (h1'.trans h2') (hRJ u hu))
  have hR'I : ∀ u ∈ unitInterval, R' u + z ∈ closedBall c δ := by
    intro u hu
    have h4 := hR'm hu
    rw [hpVd, closure_ball _ hδ0.ne', mem_closedBall, dist_eq_norm, sub_sub_eq_add_sub] at h4
    rwa [mem_closedBall, dist_eq_norm]
  have hgR : ContinuousOn (fun u => g (R (σ * u))) unitInterval := by
    have hRB : MapsTo R unitInterval (ball (c' - z') ε') := fun u hu =>
      closedBall_subset_ball (h1'.trans h2') (hRm' u hu)
    exact (hgd.continuousOn.comp hRc hRB).comp (continuous_const_mul σ).continuousOn hmul
  have hIray1 : I.localRay p true (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h =
      Curve.ofFun fun u => pt (Φ (R (σ * u) + z')) := by
    rw [hIray, ← hψ, hRd]
    refine (IGBlueprint.Lib.N79_1.map_ofFun_pt (f := fun w => w + z) hgR (mapsTo_univ _ unitInterval)
      (continuous_add_const z).continuousOn).trans ?_
    exact congrArg Curve.ofFun (funext fun u => by simp only [g, sub_add_cancel])
  have hIray2 : I.localRay p true (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h =
      Curve.ofFun fun u => pt (R' u + z) := by
    rw [hIray, ← hψ2, hR's]
    exact IGBlueprint.Lib.N79_1.map_ofFun_pt hR'c (mapsTo_univ R' unitInterval)
      (continuous_add_const z).continuousOn
  have hcpt : ∀ X : ℝ → ℂ, ContinuousOn X unitInterval → ContinuousOn (fun u => pt (X u)) unitInterval :=
    fun X hX => OnePoint.continuous_coe.comp_continuousOn hX
  -- the three claims
  refine ⟨?_, ?_, ?_⟩
  · rw [hIray2, IGBlueprint.Lib.N5_2.trace_ofFun
      (hcpt (fun u => R' u + z) (hR'c.add continuousOn_const))]
    rintro _ ⟨u, hu, rfl⟩
    exact mem_image_of_mem pt (closedBall_subset_ball (h1.trans h2) (hR'I u hu))
  · rw [hJray, IGBlueprint.Lib.N5_2.trace_ofFun
      (hcpt (fun u => R u + z') (hRc.add continuousOn_const))]
    rintro _ ⟨u, hu, rfl⟩
    exact mem_image_of_mem pt (closedBall_subset_ball (h1'.trans h2') (hRJ u hu))
  · have hF : ContinuousOn (fun u => J.logPoint (R u + z')) unitInterval := by
      refine (hcpt (fun u => LJ (R u + z'))
        (rJ.diff.continuousOn.comp (hRc.add continuousOn_const) hRS)).congr fun u hu => ?_
      exact ((logPoint_read J hJ).1 _ (hRS u hu)).symm
    have hmul' : ∀ u ∈ unitInterval, I.logPoint (Φ (R (σ * u) + z')) = J.logPoint (R (σ * u) + z') :=
      fun u hu => (hΦ.2.1 _ (hRS _ (hmul hu))).2
    have hFσ : ContinuousOn (fun u => J.logPoint (R (σ * u) + z')) unitInterval :=
      hF.comp (continuous_const_mul σ).continuousOn hmul
    have hXc : ContinuousOn (fun u => Φ (R (σ * u) + z')) unitInterval :=
      hΦ.1.comp ((hRc.add continuousOn_const).comp (continuous_const_mul σ).continuousOn hmul)
        fun u hu => hRS _ (hmul hu)
    have pI : phys I (I.localRay p true (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h) =
        Curve.ofFun fun u => J.logPoint (R (σ * u) + z') := by
      rw [hIray1]
      refine (IGBlueprint.Lib.N62_7Fin.map_ofFun (F := fun u => pt (Φ (R (σ * u) + z')))
        (P := I.logPoint ∘ value) (hcpt _ hXc) (hFσ.congr fun u hu => hmul' u hu)).trans ?_
      refine IGBlueprint.Lib.N1_2.ofFun_congr (fun u hu => ?_)
      exact hmul' u hu
    have pJ : phys J (J.localRay p true (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z' φ) =
        Curve.ofFun fun u => J.logPoint (R u + z') := by
      rw [hJray]
      exact IGBlueprint.Lib.N62_7Fin.map_ofFun (F := fun u => pt (R u + z'))
        (P := J.logPoint ∘ value) (hcpt _ (hRc.add continuousOn_const)) hF
    rw [pI, pJ]
    exact IGBlueprint.Lib.N36_3.prefix_ofFun (F := fun u => J.logPoint (R u + z')) hF ⟨hσ.1.le, hσ.2⟩

end Carried

open Carried in
/-- **The corrected `RayCarried`.** The two named premises are the lines of a marked cut, which give the growth of `I`,
and the plane graph of the flow lines (node 28.3). -/
theorem rayCarriedRead_of (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (h28 : PlaneGraph (.flow p.q 0 0)) : RayCarriedRead p := by
  intro I good s hs K hK
  have lI := hL I good.1 good.2.1
  have grows : I.grows p s (I.unselectedGrowth p s) := lI.2.2.2.2.2 s hs
  have : Nonempty AnnularCut := ⟨I⟩
  have prob : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), IsProbabilityMeasure (K J) := hK.2.2.2.1
  filter_upwards [prob, fiber_given hK, ae_given hK grows.2.1] with J hprob feq fgrow
  intro hJm _ hlaw _
  have := hprob
  have fib : ∀ᵐ h ∂K J, I.grownIn p h s J := by
    filter_upwards [feq, fgrow] with h e g
    rwa [e] at g
  have ho : J.outer = I.outer := by
    obtain ⟨h, A, -, hc⟩ := fib.exists
    exact hc.1
  by_cases hex : ∃ Ψ, Lifting I J Ψ
  swap
  · exact Eventually.of_forall fun h A T _ _ Φ hΦ => absurd ⟨Φ, hΦ.1, hΦ.2.1, hΦ.2.2.1⟩ hex
  obtain ⟨Ψ, hΨ⟩ := hex
  set R : Set ℂ := range (fun x : ℚ × ℚ => (x.1 : ℂ) + (x.2 : ℂ)*Complex.I) with hR
  have hRc : R.Countable := countable_range _
  set S : Set ℂ := ⋃ k : ℤ, ratShift k with hS
  have hSc : S.Countable := by
    refine countable_iUnion fun k => (hRc.image fun x => x + (k : ℂ) * (2 * (π : ℂ) * Complex.I)).mono ?_
    intro x hx
    obtain ⟨a, b, hab⟩ := hx
    exact ⟨x - (k : ℂ) * (2 * (π : ℂ) * Complex.I), ⟨(a, b), hab.symm⟩, sub_add_cancel _ _⟩
  set Z : Set ℂ := {w | w ∈ J.openStrip ∧ Ψ w ∈ S} with hZ
  have hZc : Z.Countable := by
    refine (hSc.biUnion fun r _ => logPoint_fibre_countable hJm (I.logPoint r)).mono ?_
    rintro w ⟨hw, hws⟩
    exact mem_biUnion (x := Ψ w) hws ⟨hw, (hΨ.2.1 w hw).2.symm⟩
  set T : Set (ℂ × ℂ × ℚ × ℚ × ℚ) := R ×ˢ (S ×ˢ univ) with hT
  set T' : Set (ℂ × ℂ × ℚ × ℚ × ℚ) := R ×ˢ (Z ×ˢ univ) with hT'
  have hTc : T.Countable := hRc.prod (hSc.prod countable_univ)
  have hT'c : T'.Countable := hRc.prod (hZc.prod countable_univ)
  have hstrip : ∀ (c : ℂ) (r : ℝ), onSphere (win (Metric.ball c r)) ⊆ J.strip → Metric.ball c r ⊆ J.openStrip := by
    intro c r h x hx
    obtain ⟨y, hy, e⟩ := h ⟨x, by rwa [IGBlueprint.Lib.N79_1.points_disc], rfl⟩
    have : y = x := OnePoint.coe_injective e
    exact this ▸ hy
  have main : ∀ᵐ φ ∂J.gaussian p, ∀ i ∈ T, ∀ i' ∈ T',
      DiscOk I S i → DiscOk J univ i' → Ψ i'.2.1 = i.2.1 →
      Metric.ball i.1 (i.2.2.2.2 : ℝ) ⊆ Ψ '' Metric.ball i'.1 (i'.2.2.1 : ℝ) →
      ∀ h : Fld I.window, restrictField J.window h = φ →
        (lineOf p I h true (.inl i)).trace ⊆ pt '' Metric.ball i.1 (i.2.2.2.2 : ℝ) ∧
        (lineOf p J φ true (.inl i')).trace ⊆ pt '' Metric.ball i'.1 (i'.2.2.2.2 : ℝ) ∧
        (phys I (lineOf p I h true (.inl i))).Prefix (phys J (lineOf p J φ true (.inl i'))) := by
    refine (ae_ball_iff hTc).2 fun i _ => (ae_ball_iff hT'c).2 fun i' _ => ?_
    by_cases hok : DiscOk I S i ∧ DiscOk J univ i' ∧ Ψ i'.2.1 = i.2.1 ∧
        Metric.ball i.1 (i.2.2.2.2 : ℝ) ⊆ Ψ '' Metric.ball i'.1 (i'.2.2.1 : ℝ)
    swap
    · exact Eventually.of_forall fun φ hi hi' he hs' => absurd ⟨hi, hi', he, hs'⟩ hok
    obtain ⟨c,z,δ,η,ε⟩ := i
    obtain ⟨c',z',δ',η',ε'⟩ := i'
    obtain ⟨⟨-, -, h1, h2, -, hzV, -⟩, ⟨-, -, h1', h2', h3', hzV', hU'⟩, hz, hsub⟩ := hok
    rw [IGBlueprint.Lib.N79_1.points_disc] at hzV hzV'
    have core := carried_core p hp h28 good.1 hJm ho hΨ c z c' z' δ η ε δ' η' ε' (by exact_mod_cast h1)
      (by exact_mod_cast h2) (by exact_mod_cast h1') (by exact_mod_cast h2') h3' hzV hzV'
      (hstrip _ _ hU') hz hsub
    filter_upwards [core] with φ hφ _ _ _ _ h hh
    exact hφ h hh
  rw [← hlaw.2] at main
  filter_upwards [ae_of_ae_map hlaw.1 main] with h hh A T0 _ _ Φ hΦ _ _ c z δ η ε hi c' z' δ' η' ε' hi' hΦz hsub
  have hEq : EqOn Φ Ψ J.openStrip := lifting_unique good.1 hJm ⟨hΦ.1, hΦ.2.1, hΦ.2.2.1⟩ hΨ
  have hU' : Metric.ball c' (ε' : ℝ) ⊆ J.openStrip := hstrip _ _ hi'.2.2.2.2.2.2
  have hzV' : z' ∈ Metric.ball c' (δ' : ℝ) := by
    have := hi'.2.2.2.2.2.1
    rwa [IGBlueprint.Lib.N79_1.points_disc] at this
  have hδε : (δ' : ℝ) ≤ ε' := by exact_mod_cast (hi'.2.2.1.trans hi'.2.2.2.1).le
  have hδS : Metric.ball c' (δ' : ℝ) ⊆ J.openStrip := (Metric.ball_subset_ball hδε).trans hU'
  have hz'S : z' ∈ J.openStrip := hδS hzV'
  have hΨz : Ψ z' = z := (hEq hz'S).symm.trans hΦz
  have hsubΨ : Metric.ball c (ε : ℝ) ⊆ Ψ '' Metric.ball c' (δ' : ℝ) := (hEq.mono hδS).image_eq ▸ hsub
  have m1 : (c,z,δ,η,ε) ∈ T := by
    obtain ⟨a, b, hc⟩ := hi.1
    exact ⟨⟨(a, b), hc.symm⟩, hi.2.1, mem_univ _⟩
  have m2 : (c',z',δ',η',ε') ∈ T' := by
    obtain ⟨a, b, hc⟩ := hi'.1
    refine ⟨⟨(a, b), hc.symm⟩, ⟨hz'S, ?_⟩, mem_univ _⟩
    rw [hΨz]; exact hi.2.1
  exact hh _ m1 _ m2 hi hi' hΨz hsubΨ h rfl

end IGBlueprint.Root79Line2

