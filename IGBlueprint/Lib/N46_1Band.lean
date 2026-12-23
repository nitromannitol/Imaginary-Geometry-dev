import IGBlueprint.RegularPair
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N34_4Clear44
import InteractingSLE.Foundations.PrimeEnd.Jordan

/-! Plane topology for node 46.1: the lens carries Jordan disks of the half plane to Jordan disks, a Jordan
curve inside a Jordan curve is all of it, and the packed trace of an arm which goes to infinity. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-- A Jordan curve on the sphere. -/
def IsLoop (C : Set Sph) : Prop :=
  ∃ f : ℂ → Sph, ContinuousOn f (Metric.sphere 0 1) ∧ InjOn f (Metric.sphere 0 1) ∧
    f '' Metric.sphere 0 1 = C

/-! ### Circle -/

/-- A continuous injective self map of the unit circle is onto. -/
theorem circle_surj (h : ℂ → ℂ) (hc : ContinuousOn h (sphere 0 1)) (hi : InjOn h (sphere 0 1))
    (hm : MapsTo h (sphere 0 1) (sphere 0 1)) : sphere (0 : ℂ) 1 ⊆ h '' sphere 0 1 := by
  intro p hp
  by_contra hnot
  have hp1 : ‖p‖ = 1 := by simpa using hp
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  set g : ℂ → ℂ := fun z => h z * (-p)⁻¹ with hg
  have hgn : ∀ z ∈ sphere (0 : ℂ) 1, ‖g z‖ = 1 := by
    intro z hz
    have : ‖h z‖ = 1 := by simpa using hm hz
    simp [hg, this, hp1]
  have hslit : ∀ z ∈ sphere (0 : ℂ) 1, g z ∈ Complex.slitPlane := by
    intro z hz
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun harg => hnot ⟨z, hz, ?_⟩, fun h0 => by simpa [h0] using hgn z hz⟩
    have h1 := Complex.norm_mul_exp_arg_mul_I (g z)
    rw [hgn z hz, harg, Complex.exp_pi_mul_I] at h1
    simp only [Complex.ofReal_one, one_mul, hg] at h1
    have h2 := congrArg (fun w => w * (-p)) h1
    rw [mul_assoc, inv_mul_cancel₀ (neg_ne_zero.2 hp0), mul_one] at h2
    rw [← h2]
    ring
  set φ : ℂ → ℝ := fun z => (g z).arg with hφ
  have hφc : ContinuousOn φ (sphere 0 1) := fun z hz =>
    (Complex.continuousAt_arg (hslit z hz)).comp_continuousWithinAt
      ((hc z hz).mul continuousWithinAt_const)
  have hφi : InjOn φ (sphere 0 1) := by
    intro z hz w hw e
    refine hi hz hw ?_
    have h1 : g z = g w := by
      have a := Complex.norm_mul_exp_arg_mul_I (g z)
      have b := Complex.norm_mul_exp_arg_mul_I (g w)
      rw [hgn z hz] at a
      rw [hgn w hw] at b
      rw [← a, ← b]
      show _ * Complex.exp ((φ z : ℂ) * Complex.I) = _ * Complex.exp ((φ w : ℂ) * Complex.I)
      rw [e]
    exact mul_right_cancel₀ (inv_ne_zero (neg_ne_zero.2 hp0)) h1
  have hneg : ∀ z ∈ sphere (0 : ℂ) 1, -z ∈ sphere (0 : ℂ) 1 := fun z hz => by simpa using hz
  have hS : IsPreconnected (sphere (0 : ℂ) 1) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0 1
  set ψ : ℂ → ℝ := fun z => φ z - φ (-z) with hψ
  have hψc : ContinuousOn ψ (sphere 0 1) :=
    hφc.sub (hφc.comp continuous_neg.continuousOn hneg)
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hodd : ψ (-1) = -ψ 1 := by simp [hψ]
  have hz : ∃ z ∈ sphere (0 : ℂ) 1, ψ z = 0 := by
    rcases le_total (ψ 1) 0 with hs | hs
    · exact hS.intermediate_value h1 (hneg 1 h1) hψc ⟨hs, by rw [hodd]; linarith⟩
    · exact hS.intermediate_value (hneg 1 h1) h1 hψc ⟨by rw [hodd]; linarith, hs⟩
  obtain ⟨z, hz, h0⟩ := hz
  have e := hφi hz (hneg z hz) (by simpa [hψ, sub_eq_zero] using h0)
  have : z = 0 := by linear_combination (1 / 2 : ℂ) * e
  rw [this] at hz
  simp at hz

/-- A Jordan curve inside a Jordan curve is all of it. -/
theorem loop_sub (C D : Set Sph) (hC : IsLoop C) (hD : IsLoop D) (h : C ⊆ D) : C = D := by
  obtain ⟨f, hfc, hfi, rfl⟩ := hC
  obtain ⟨g, hgc, hgi, rfl⟩ := hD
  refine h.antisymm ?_
  set S := sphere (0 : ℂ) 1
  have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  let E : S → g '' S := fun z => ⟨g z, mem_image_of_mem g z.2⟩
  have hE : Function.Bijective E := by
    refine ⟨fun a b e => Subtype.ext (hgi a.2 b.2 (congrArg Subtype.val e)), ?_⟩
    rintro ⟨y, z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have hEc : Continuous E := hgc.domRestrict.subtype_mk _
  let Φ : S ≃ₜ g '' S := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective E hE) hEc
  let F : S → g '' S := fun z => ⟨f z, h (mem_image_of_mem f z.2)⟩
  have hFc : Continuous F := hfc.domRestrict.subtype_mk _
  classical
  let k : ℂ → ℂ := fun z => if hz : z ∈ S then (Φ.symm (F ⟨z, hz⟩) : ℂ) else 0
  have hk : ∀ z : S, k z = (Φ.symm (F z) : ℂ) := fun z => dif_pos z.2
  have hkc : ContinuousOn k S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : S.domRestrict k = fun z => (Φ.symm (F z) : ℂ) := funext hk
    rw [this]
    exact continuous_subtype_val.comp (Φ.symm.continuous.comp hFc)
  have hgk : ∀ z ∈ S, g (k z) = f z := by
    intro z hz
    have := congrArg Subtype.val (Φ.apply_symm_apply (F ⟨z, hz⟩))
    rw [hk ⟨z, hz⟩]
    exact this
  have hki : InjOn k S := fun a ha b hb e =>
    hfi ha hb (by rw [← hgk a ha, ← hgk b hb, e])
  have hkm : MapsTo k S S := fun z hz => by
    rw [hk ⟨z, hz⟩]
    exact (Φ.symm _).2
  rintro y ⟨w, hw, rfl⟩
  obtain ⟨z, hz, rfl⟩ := circle_surj k hkc hki hkm hw
  exact ⟨z, hz, (hgk z hz).symm⟩

/-! ### Disks -/

theorem closure_disc : closure disc = pt '' closedBall (0 : ℂ) 1 := by
  have e : closure D = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  refine (closure_minimal (image_mono (show D ⊆ closedBall (0 : ℂ) 1 from ball_subset_closedBall))
    ?_).antisymm ?_
  · exact ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  · rw [← e]
    exact image_closure_subset_closure_image OnePoint.continuous_coe

/-- The frontier of a Jordan disk is a Jordan curve, and the disk is open. -/
theorem disk_rim (G : Region) (hG : JordanDisk G) : IsOpen G ∧ IsLoop (frontier G) := by
  obtain ⟨f, ⟨⟨-, hGr, hbij, -, -⟩, hfc⟩, hfi⟩ := hG
  refine ⟨hGr.1, f ∘ pt, ?_, ?_, ?_⟩
  all_goals
    have hsph : ∀ z ∈ sphere (0 : ℂ) 1, pt z ∈ closure disc := fun z hz => by
      rw [closure_disc]
      exact mem_image_of_mem pt (sphere_subset_closedBall hz)
  · exact hfc.comp OnePoint.continuous_coe.continuousOn hsph
  · intro a ha b hb e
    exact OnePoint.coe_injective (hfi (hsph a ha) (hsph b hb) e)
  have hcpt : IsCompact (closure (disc : Set Sph)) := isClosed_closure.isCompact
  have himg : f '' closure disc = closure G := by
    rw [← hbij.image_eq]
    refine (ContinuousOn.image_closure hfc).antisymm (closure_minimal (image_mono subset_closure) ?_)
    exact (hcpt.image_of_continuousOn hfc).isClosed
  have hds : (disc : Set Sph) ⊆ closure disc := subset_closure
  have hdiff : closure disc \ disc = pt '' sphere (0 : ℂ) 1 := by
    rw [closure_disc]
    show pt '' closedBall (0 : ℂ) 1 \ pt '' ball 0 1 = _
    rw [← image_sdiff OnePoint.coe_injective (f := pt), closedBall_sdiff_ball]
  rw [hGr.1.frontier_eq, ← himg, ← hbij.image_eq, ← hfi.image_sdiff_subset hds, hdiff, image_image]
  rfl

/-- A bounded planar Jordan domain is a Jordan disk. -/
theorem jordanDisk_pt {U : Set ℂ} (hopen : IsOpen U) (hconn : IsConnected U) (hbound : IsBounded U)
    (hJ : LQGMetric.JordanMap.IsJordanCurve (frontier U)) : JordanDisk (pt '' U) := by
  obtain ⟨p₀, hp₀⟩ := hconn.nonempty
  have hDeq := InteractingSLE.connectedComponentIn_compl_frontier_eq hopen hconn hp₀
  have hp₀Γ : p₀ ∈ (frontier U)ᶜ := by
    rw [← hDeq] at hp₀; exact connectedComponentIn_subset _ _ hp₀
  obtain ⟨φ, hφc, hφi, hφd, -, hφball, -⟩ :=
    InteractingSLE.Foundations.Schoenflies.schoenflies_disc hJ hp₀Γ (by rw [hDeq]; exact hbound)
  rw [hDeq] at hφball
  let f : Sph → Sph := fun z => pt (φ (value z))
  have hf : ∀ z : ℂ, f (pt z) = pt (φ z) := fun _ => rfl
  have hval : ContinuousOn value (pt '' closedBall (0 : ℂ) 1) := by
    rintro x ⟨z, -, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    exact OnePoint.continuousAt_coe.2 (continuousAt_id.congr (Eventually.of_forall fun _ => rfl))
  have hfc : ContinuousOn f (closure disc) := by
    rw [closure_disc]
    refine OnePoint.continuous_coe.comp_continuousOn (hφc.comp hval ?_)
    rintro x ⟨z, hz, rfl⟩
    exact hz
  have hfi : InjOn f (closure disc) := by
    rw [closure_disc]
    rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ e
    exact congrArg pt (hφi ha hb (OnePoint.coe_injective e))
  have hdisc : IsRegion (disc : Set Sph) :=
    ⟨OnePoint.isOpenMap_coe _ isOpen_ball,
      ((convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.2 one_pos)).image _
        OnePoint.continuous_coe.continuousOn⟩
  have hU : IsRegion (pt '' U) :=
    ⟨OnePoint.isOpenMap_coe _ hopen, hconn.image _ OnePoint.continuous_coe.continuousOn⟩
  refine ⟨f, ⟨⟨hdisc, hU, ?_, hfc.mono subset_closure, ?_⟩, hfc⟩, hfi⟩
  · refine ⟨?_, hfi.mono subset_closure, ?_⟩
    · rintro x ⟨z, hz, rfl⟩
      exact mem_image_of_mem pt (hφball ▸ mem_image_of_mem φ hz)
    · rintro y ⟨w, hw, rfl⟩
      rw [← hφball] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      exact ⟨pt z, mem_image_of_mem pt hz, rfl⟩
  · intro z hz _
    have hz' : z ∈ ball (0 : ℂ) 1 := by
      obtain ⟨w, hw, e⟩ := hz
      exact OnePoint.coe_injective e ▸ hw
    exact hφd.differentiableAt (isOpen_ball.mem_nhds hz')

/-! ### The compression -/

def packC (z : ℂ) : ℂ :=
  (squeeze z.re : ℂ) + (((1 - |squeeze z.re|) * squeeze z.im : ℝ) : ℂ) * Complex.I

theorem packed_eq (z : ℂ) : packed z = pt (packC z) := by
  show pt _ = pt _
  unfold packC
  push_cast
  rfl

theorem tan_squeeze (x : ℝ) : Real.tan (π * squeeze x / 2) = x := by
  have : π * squeeze x / 2 = Real.arctan x := by
    unfold squeeze
    field_simp
  rw [this, Real.tan_arctan]

theorem squeeze_tan {t : ℝ} (ht : |t| < 1) : squeeze (Real.tan (π * t / 2)) = t := by
  have h := abs_lt.1 ht
  have hpi := Real.pi_pos
  unfold squeeze
  rw [Real.arctan_tan (by nlinarith) (by nlinarith)]
  field_simp

theorem abs_squeeze_lt' (x : ℝ) : |squeeze x| < 1 := by
  have hpi := Real.pi_pos
  have h1 := Real.neg_pi_div_two_lt_arctan x
  have h2 := Real.arctan_lt_pi_div_two x
  unfold squeeze
  rw [abs_lt, lt_div_iff₀ hpi, div_lt_iff₀ hpi]
  constructor <;> linarith

/-- The compression is an open map of the plane. -/
theorem isOpen_packC {U : Set ℂ} (hU : IsOpen U) : IsOpen (packC '' U) := by
  set Dm : Set ℂ := {w | |w.re| < 1 ∧ |w.im| < 1 - |w.re|} with hDm
  set Q : ℂ → ℂ := fun w => (Real.tan (π * w.re / 2) : ℂ) +
    (Real.tan (π * (w.im / (1 - |w.re|)) / 2) : ℂ) * Complex.I with hQ
  have hre : ∀ z, (packC z).re = squeeze z.re := fun z => by
    simp [packC, -Complex.ofReal_mul, -Complex.ofReal_sub]
  have him : ∀ z, (packC z).im = (1 - |squeeze z.re|) * squeeze z.im := fun z => by
    simp [packC, -Complex.ofReal_mul, -Complex.ofReal_sub]
  have hpos : ∀ x : ℝ, 0 < 1 - |squeeze x| := fun x => by
    have := abs_squeeze_lt' x
    linarith
  have hDo : IsOpen Dm := by
    refine IsOpen.inter (isOpen_lt Complex.continuous_re.abs continuous_const)
      (isOpen_lt Complex.continuous_im.abs (continuous_const.sub Complex.continuous_re.abs))
  have hmem : ∀ z, packC z ∈ Dm := by
    intro z
    refine ⟨by rw [hre]; exact abs_squeeze_lt' _, ?_⟩
    rw [him, hre, abs_mul, abs_of_pos (hpos _)]
    exact mul_lt_of_lt_one_right (hpos _) (abs_squeeze_lt' _)
  have hQP : ∀ z, Q (packC z) = z := by
    intro z
    simp only [hQ, hre, him]
    rw [mul_div_assoc, mul_div_cancel_left₀ _ (hpos z.re).ne', ← mul_div_assoc, tan_squeeze,
      tan_squeeze]
    exact Complex.re_add_im z
  have hPQ : ∀ w ∈ Dm, packC (Q w) = w := by
    rintro w ⟨h1, h2⟩
    have h3 : 0 < 1 - |w.re| := by linarith
    have h4 : |w.im / (1 - |w.re|)| < 1 := by
      rw [abs_div, abs_of_pos h3, div_lt_one h3]
      exact h2
    have r : (Q w).re = Real.tan (π * w.re / 2) := by
      simp [hQ, -Complex.ofReal_tan]
    have i : (Q w).im = Real.tan (π * (w.im / (1 - |w.re|)) / 2) := by
      simp [hQ, -Complex.ofReal_tan]
    apply Complex.ext
    · rw [hre, r, squeeze_tan h1]
    · rw [him, r, i, squeeze_tan h1, squeeze_tan h4, mul_div_cancel₀ _ h3.ne']
  have hQc : ContinuousOn Q Dm := by
    have htan : ∀ t : ℝ, |t| < 1 → ContinuousAt Real.tan (π * t / 2) := by
      intro t ht
      have h := abs_lt.1 ht
      have hpi := Real.pi_pos
      exact Real.continuousAt_tan.2
        (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩).ne'
    rintro w ⟨h1, h2⟩
    have h3 : 0 < 1 - |w.re| := by linarith
    have h4 : |w.im / (1 - |w.re|)| < 1 := by
      rw [abs_div, abs_of_pos h3, div_lt_one h3]
      exact h2
    refine ContinuousAt.continuousWithinAt ?_
    have a : ContinuousAt (fun v : ℂ => Real.tan (π * v.re / 2)) w :=
      (htan _ h1).comp_of_eq (f := fun v : ℂ => π * v.re / 2)
        ((continuousAt_const.mul Complex.continuous_re.continuousAt).div_const 2) rfl
    have hq : ContinuousAt (fun v : ℂ => v.im / (1 - |v.re|)) w :=
      Complex.continuous_im.continuousAt.div
        (continuousAt_const.sub Complex.continuous_re.abs.continuousAt) h3.ne'
    have b : ContinuousAt (fun v : ℂ => Real.tan (π * (v.im / (1 - |v.re|)) / 2)) w :=
      (htan _ h4).comp_of_eq (f := fun v : ℂ => π * (v.im / (1 - |v.re|)) / 2)
        ((continuousAt_const.mul hq).div_const 2) rfl
    exact (Complex.continuous_ofReal.continuousAt.comp a).add
      ((Complex.continuous_ofReal.continuousAt.comp b).mul continuousAt_const)
  have e : packC '' U = Dm ∩ Q ⁻¹' U := by
    refine Subset.antisymm ?_ ?_
    · rintro w ⟨z, hz, rfl⟩
      exact ⟨hmem z, by rw [mem_preimage, hQP]; exact hz⟩
    · rintro w ⟨hw, hq⟩
      exact ⟨Q w, hq, hPQ w hw⟩
  rw [e]
  exact hQc.isOpen_inter_preimage hDo hU

theorem isOpen_packed {U : Set ℂ} (hU : IsOpen U) : IsOpen (packed '' U) := by
  have e : packed '' U = pt '' (packC '' U) := by
    rw [image_image]
    exact image_congr fun z _ => packed_eq z
  rw [e]
  exact OnePoint.isOpenMap_coe _ (isOpen_packC hU)

/-! ### The lens -/

theorem exchange_back (y : Sph) : exchange (exchange y) = y := by
  induction y using OnePoint.rec with
  | infty =>
    show exchange (exchange pole) = pole
    simp [exchange, invert, dilation, atInfinity, pole, pt]
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      simp [exchange, invert, dilation, atInfinity, pole, pt]
    · have h := IGBlueprint.Lib.N17_2Raw.exchange_pt hz
      show exchange (exchange (pt z)) = pt z
      rw [h, IGBlueprint.Lib.N17_2Raw.exchange_pt (by simpa using inv_ne_zero hz)]
      congr 1
      push_cast
      rw [mul_inv, inv_inv, inv_neg_one]
      ring

theorem exchange_half_mem {x : Sph} (hx : x ∈ half) : exchange x ∈ half := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hz0 : z ≠ 0 := by
    rintro rfl
    have h : (0 : ℝ) < (0 : ℂ).im := hz
    simp at h
  rw [IGBlueprint.Lib.N17_2Raw.exchange_pt hz0]
  refine mem_image_of_mem pt ?_
  have hz' : 0 < z.im := hz
  have : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
  show 0 < (((-1 : ℝ) : ℂ) * z⁻¹).im
  rw [show (((-1 : ℝ) : ℂ) * z⁻¹) = -z⁻¹ by push_cast; ring, Complex.neg_im, Complex.inv_im,
    neg_div, neg_neg]
  exact div_pos hz' this

theorem exchange_half : exchange '' half = half := by
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨x, hx, rfl⟩
    exact exchange_half_mem hx
  · intro y hy
    exact ⟨exchange y, exchange_half_mem hy, exchange_back y⟩

theorem exchange_closure : MapsTo exchange (closure half) (closure half) := fun x hx =>
  map_mem_closure IGBlueprint.Lib.N17_2Rev.continuous_exchange hx fun _ h => exchange_half_mem h

/-- A valid lens carries the half plane to its room and Jordan disks of the half plane to Jordan disks,
with their closures and frontiers. -/
theorem push_disk (l : Lens) (hl : l.valid) :
    ContinuousOn (l.chart ∘ exchange) (closure half) ∧ InjOn (l.chart ∘ exchange) (closure half) ∧
      (l.chart ∘ exchange) '' half = l.room ∧
      ∀ A : Region, JordanDisk A → A ⊆ half →
        JordanDisk ((l.chart ∘ exchange) '' A) ∧
          closure ((l.chart ∘ exchange) '' A) = (l.chart ∘ exchange) '' closure A ∧
          frontier ((l.chart ∘ exchange) '' A) = (l.chart ∘ exchange) '' frontier A := by
  obtain ⟨huni, hmaps, hcont, hbij, -⟩ := hl
  set F := l.chart ∘ exchange with hF
  have hFc : ContinuousOn F (closure half) :=
    hcont.comp IGBlueprint.Lib.N17_2Rev.continuous_exchange.continuousOn exchange_closure
  have hex : Function.Injective exchange :=
    Function.LeftInverse.injective (g := exchange) exchange_back
  have hFi : InjOn F (closure half) := hbij.injOn.comp hex.injOn exchange_closure
  have himg : F '' half = l.chart '' half := by
    rw [hF, image_comp, exchange_half]
  have hroom : F '' half = l.room := by
    rw [himg]
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨x, hx, rfl⟩
      exact hmaps hx
    · rintro y ⟨v, hv, rfl⟩
      obtain ⟨x, hx, e⟩ := huni.2.2.1.surjOn
        (show pt v ∈ onSphere l.dom from mem_image_of_mem pt hv)
      obtain ⟨v', -, e'⟩ := hmaps hx
      refine ⟨x, hx, ?_⟩
      have h1 : unpack (l.chart x) = v := OnePoint.coe_injective e
      have h2 : unpack (packed v') = v' :=
        IGBlueprint.Lib.N34_3.packed_injective
          (Classical.epsilon_spec (p := fun z => packed z = packed v') ⟨v', rfl⟩)
      rw [← e', h2] at h1
      rw [← e', h1]
  refine ⟨hFc, hFi, hroom, fun A hA hAh => ?_⟩
  have hopen : IsOpen l.room := isOpen_packed l.dom.2
  have hrimA := disk_rim A hA
  have hAr : IsRegion A := by
    obtain ⟨f, ⟨⟨-, h, -⟩, -⟩, -⟩ := hA
    exact h
  have hAcl : closure A ⊆ closure half := closure_mono hAh
  have hAcpt : IsCompact (closure A) := isClosed_closure.isCompact
  have hcl : closure (F '' A) = F '' closure A := by
    refine Subset.antisymm (closure_minimal (image_mono subset_closure)
      (hAcpt.image_of_continuousOn (hFc.mono hAcl)).isClosed) ?_
    exact (hFc.mono hAcl).image_closure
  have hFAroom : F '' A ⊆ l.room := hroom ▸ image_mono hAh
  have hAo : IsOpen (F '' A) := by
    have hK : IsCompact (closure half \ A) := (isClosed_closure.sdiff hrimA.1).isCompact
    have e : F '' A = l.room ∩ (F '' (closure half \ A))ᶜ := by
      refine Subset.antisymm ?_ ?_
      · rintro y ⟨a, ha, rfl⟩
        refine ⟨hFAroom (mem_image_of_mem F ha), ?_⟩
        rintro ⟨b, hb, e⟩
        exact hb.2 (hFi hb.1 (subset_closure (hAh ha)) e ▸ ha)
      · rintro y ⟨hy, hn⟩
        rw [← hroom] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        by_cases haA : a ∈ A
        · exact mem_image_of_mem F haA
        · exact absurd (mem_image_of_mem F (show a ∈ closure half \ A from ⟨subset_closure ha, haA⟩)) hn
    rw [e]
    exact hopen.inter (hK.image_of_continuousOn (hFc.mono sdiff_subset)).isClosed.isOpen_compl
  have hfr : frontier (F '' A) = F '' frontier A := by
    rw [hAo.frontier_eq, hcl, hrimA.1.frontier_eq,
      (hFi.mono hAcl).image_sdiff_subset subset_closure]
  refine ⟨?_, hcl, hfr⟩
  set U : Set ℂ := pt ⁻¹' (F '' A) with hU
  have hfin : F '' A ⊆ range pt := by
    rintro y hy
    obtain ⟨v, -, rfl⟩ := hFAroom hy
    exact ⟨packC v, (packed_eq v).symm⟩
  have hptU : pt '' U = F '' A := image_preimage_eq_of_subset hfin
  have hUo : IsOpen U := hAo.preimage OnePoint.continuous_coe
  have hUc : IsConnected U := by
    have hcon : IsConnected (F '' A) :=
      hAr.2.image F (hFc.mono (subset_closure.trans hAcl))
    rw [← hptU] at hcon
    exact ⟨hcon.nonempty.of_image,
      (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.isPreconnected_image.1 hcon.isPreconnected⟩
  have hUb : IsBounded U := by
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun w hw => ?_
    obtain ⟨v, -, e⟩ := hFAroom hw
    rw [packed_eq] at e
    have hw' : packC v = w := OnePoint.coe_injective e
    rw [mem_closedBall_zero_iff, ← hw']
    have h1 := abs_squeeze_lt' v.re
    have h2 := abs_squeeze_lt' v.im
    have h3 : |(1 - |squeeze v.re|) * squeeze v.im| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - |squeeze v.re|)]
      have := abs_nonneg (squeeze v.re)
      exact mul_le_one₀ (by linarith) (abs_nonneg _) h2.le
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    linarith
  have hJ : LQGMetric.JordanMap.IsJordanCurve (frontier U) := by
    obtain ⟨g, hgc, hgi, hge⟩ := hrimA.2
    have hsub : F '' frontier A ⊆ range pt := by
      rw [← hfr]
      refine frontier_subset_closure.trans ?_
      rw [hcl]
      rintro y ⟨a, ha, rfl⟩
      have : F a ∈ closure l.room := hroom ▸ (hFc.image_closure (mem_image_of_mem F (hAcl ha)))
      have hsq : closure l.room ⊆ pt '' closedBall (0 : ℂ) 2 := by
        refine closure_minimal ?_
          ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
        rintro y ⟨v, -, rfl⟩
        refine ⟨packC v, ?_, (packed_eq v).symm⟩
        have h1 := abs_squeeze_lt' v.re
        have h2 := abs_squeeze_lt' v.im
        have h3 : |(1 - |squeeze v.re|) * squeeze v.im| ≤ 1 := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - |squeeze v.re|)]
          have := abs_nonneg (squeeze v.re)
          exact mul_le_one₀ (by linarith) (abs_nonneg _) h2.le
        rw [mem_closedBall_zero_iff]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        linarith
      exact image_subset_range _ _ (hsq this)
    have hfrU : frontier U = pt ⁻¹' (F '' frontier A) := by
      rw [← hfr, hU]
      exact ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap.preimage_frontier_eq_frontier_preimage
        OnePoint.continuous_coe _).symm
    set h : ℂ → ℂ := fun z => value (F (g z)) with hh
    have hgf : ∀ z ∈ sphere (0 : ℂ) 1, g z ∈ frontier A := fun z hz => hge ▸ mem_image_of_mem g hz
    have hpt : ∀ z ∈ sphere (0 : ℂ) 1, pt (h z) = F (g z) := by
      intro z hz
      obtain ⟨w, hw⟩ := hsub (mem_image_of_mem F (hgf z hz))
      rw [hh]
      simp only
      rw [← hw]
      rfl
    have hgcl : MapsTo g (sphere 0 1) (closure half) := fun z hz =>
      hAcl (frontier_subset_closure (hgf z hz))
    refine ⟨h, ?_, ?_, ?_⟩
    · have : ContinuousOn (fun z => pt (h z)) (sphere 0 1) :=
        (hFc.comp hgc hgcl).congr hpt
      exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff.2 this
    · intro a ha b hb e
      refine hgi ha hb (hFi (hgcl ha) (hgcl hb) ?_)
      rw [← hpt a ha, ← hpt b hb, e]
    · rw [hfrU, ← hge, image_image]
      refine Subset.antisymm ?_ ?_
      · rintro w ⟨z, hz, rfl⟩
        exact ⟨z, hz, (hpt z hz).symm⟩
      · rintro w ⟨z, hz, e⟩
        exact ⟨z, hz, OnePoint.coe_injective ((hpt z hz).trans e)⟩
  rw [← hptU]
  exact jordanDisk_pt hUo hUc hUb hJ

/-! ### Arms -/

/-- The packed arc of a continuous arm which goes to infinity. -/
theorem arc_trace (a : OffRay) (hc : Continuous a.u) (hi : a.toInfinity) :
    a.packedArc.trace ⊆ insert (pt 1) (packed '' (a.u '' Ici 0)) := by
  set f : ℝ → Sph := fun t => if t < 1 then packed (a.u (t / (1 - t))) else pt 1 with hf
  have hfc : ContinuousOn f unitInterval := by
    intro t ht
    rcases ht.2.lt_or_eq with h | rfl
    · refine ContinuousAt.continuousWithinAt ?_
      have h0 : (1 : ℝ) - t ≠ 0 := by
        have : (0 : ℝ) < 1 - t := by linarith
        exact this.ne'
      have h1 : ContinuousAt (fun s : ℝ => packed (a.u (s / (1 - s)))) t :=
        IGBlueprint.Lib.N34_3.continuous_packed.continuousAt.comp
          (hc.continuousAt.comp (continuousAt_id.div (continuousAt_const.sub continuousAt_id) h0))
      refine h1.congr ?_
      filter_upwards [Iio_mem_nhds h] with s hs
      exact (if_pos hs).symm
    · have h1 : f 1 = pt 1 := if_neg (lt_irrefl _)
      have hlim : Tendsto (fun s : ℝ => packed (a.u (s / (1 - s)))) (𝓝[<] 1) (𝓝 (pt ((1 : ℝ) : ℂ))) := by
        have hq : Tendsto (fun s : ℝ => s / (1 - s)) (𝓝[<] 1) atTop := by
          have hn : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · have := ((continuous_const.sub continuous_id).tendsto (1 : ℝ)
                (f := fun s : ℝ => 1 - s))
              simpa using this.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
              exact sub_pos.2 hs
          have hinv := tendsto_inv_nhdsGT_zero.comp hn
          exact (tendsto_id.mono_left nhdsWithin_le_nhds).pos_mul_atTop one_pos hinv
        exact IGBlueprint.Lib.N34_3.tendsto_packed (w := fun s => a.u (s / (1 - s)))
          (by norm_num) IGBlueprint.Lib.N34_3.tendsto_squeeze_atTop (hi.comp hq)
      have h2 : ContinuousWithinAt f (Iio 1) 1 := by
        show Tendsto f (𝓝[<] 1) (𝓝 (f 1))
        rw [h1]
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
        exact (if_pos hs).symm
      have h3 : ContinuousWithinAt f (Iic 1) 1 := by
        rw [← Iio_insert]
        exact h2.insert
      exact h3.mono fun s hs => hs.2
  show (Curve.ofFun f).trace ⊆ _
  rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun hfc]
  rintro y ⟨t, ht, rfl⟩
  by_cases h : t < 1
  · refine Or.inr ⟨a.u (t / (1 - t)), mem_image_of_mem _ ?_, (if_pos h).symm⟩
    exact div_nonneg ht.1 (by linarith)
  · exact Or.inl (if_neg h)

end IGBlueprint.Lib.N46_1
