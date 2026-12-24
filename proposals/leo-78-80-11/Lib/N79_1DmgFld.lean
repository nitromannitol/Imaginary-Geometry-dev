import IGBlueprint.Lib.N79_1DlvThr
import IGBlueprint.Lib.N79_1RulNeaCmp
import IGBlueprint.Lib.N79_1LwcMen
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N5_3FinField
import IGBlueprint.Lib.N27_1_BankPlace

/-!
# `ChordStep` of node 79.1: the two readings of one field

`inj_disk`: the map to the physical window is injective on a disk of `J`. `chart_rel`: the chart of the image disk is the image of the chart of `J` after a scaling.
`read_rel`: the field read in the image disk is the scaled field read in the disk of `J`, up to a constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

namespace IGBlueprint.Lib.N79_1Dmg

open IGBlueprint IGBlueprint.Lib N79_1Rul N79_1Dlv
open IGBlueprint.Root79Tail (Grown Closes)
open IGBlueprint.Lib.N79_1PosSta (E map_facts maps_window)
open IGBlueprint.Lib.N29_5Fin (Below Gap)

variable {I J : AnnularCut} {A B C : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} {D : Chamber}

/-- The map to the physical window is injective on a disk between line 1 and its translate. -/
theorem inj_disk (R : Rest I J A B C T Φ Φc) (hD : D ∈ J.disks C true) : InjOn (E J) (pt ⁻¹' D.U) := by
  have P := R.properJ
  obtain ⟨G, hG⟩ := R.ordJ
  obtain ⟨h1, h2, -⟩ := hG.2.2 0
  have hb : Below (J.extendedLine C).pos (deck 1 ∘ (J.extendedLine C).pos) := by
    have b1 : Below (deck 0 ∘ (J.extendedLine C).pos) (deck 0 ∘ (J.extendedLine G).pos) := ⟨h1.1, h1.2.1⟩
    have b2 : Below (deck 0 ∘ (J.extendedLine G).pos) (deck (0 + 1) ∘ (J.extendedLine C).pos) := ⟨h2.1, h2.2.1⟩
    have b := b1.trans b2
    rwa [N29_5Fin.deck_zero_comp, zero_add] at b
  have gap : ∀ u : ℂ, pt u ∈ D.U → u ∈ Gap (J.extendedLine C).pos (deck 1 ∘ (J.extendedLine C).pos) := fun u hu => by
    obtain ⟨v, hv, e⟩ := hD.2.2.1 hu
    rw [← OnePoint.coe_injective e]; exact hv
  intro a ha b hb' he
  obtain ⟨j, hj⟩ := (map_facts R.grown.markJ).2.1 a (Rdg.disk_strip hD ha) b (Rdg.disk_strip hD hb') he
  have hj' : b = deck j a := by rw [hj]; simp only [deck, fullTurn]; push_cast; ring
  have hbg := gap b hb'
  rw [hj'] at hbg ⊢
  exact (N79_1Rul.Nea.gap_inj P hb (gap a ha) hbg).symm

/-- **The two charts differ by a scaling.** -/
theorem chart_rel (hD' : image Φc D ∈ I.disks B true)
    (hc : StripChart (read Φc ∘ D.chart) (image Φc D).U (image Φc D).enter (image Φc D).leave) :
    ∃ c : ℝ, 0 < c ∧ EqOn (image Φc D).chart ((read Φc ∘ D.chart) ∘ dilation c) (closure half) := by
  refine N17_2Chart.stripChart_unique ?_ (chart_strip hD'.2.1) hc
  rintro ⟨x, -, hx⟩
  exact OnePoint.coe_ne_infty _ hx

theorem scale_H {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ∈ H) : (c : ℂ) * z ∈ H := by
  have h : 0 < z.im := hz
  show 0 < ((c : ℂ) * z).im
  rw [Complex.im_ofReal_mul]; exact mul_pos hc h

section Read

variable {c : ℝ} {a a' : ℂ → ℝ} {p : PairParameters}

/-- The chart of the image disk in the coordinate of the strip. -/
theorem coord_rel (hcl : Closes I J Φ Φc) (hD : D ∈ J.disks C true) (hc : 0 < c)
    (he : EqOn (image Φc D).chart ((read Φc ∘ D.chart) ∘ dilation c) (closure half)) {z : ℂ} (hz : z ∈ H) :
    localCoord (image Φc D).chart z = Φ (localCoord D.chart ((c : ℂ) * z)) := by
  have h1 : localCoord (image Φc D).chart z = Φc (localCoord D.chart ((c : ℂ) * z)) :=
    congrArg value (he (subset_closure (show pt z ∈ half from ⟨z, hz, rfl⟩)))
  rw [h1]
  exact hcl.eq (Rdg.disk_strip hD ((Rdg.chart_conf hD).2.mapsTo (scale_H hc hz)))

/-- **The two turnings differ by a constant.** -/
theorem turn_rel (g : Grown I J A T Φ) (hcl : Closes I J Φ Φc) (hD : D ∈ J.disks C true) (hD' : image Φc D ∈ I.disks B true) (hc : 0 < c)
    (he : EqOn (image Φc D).chart ((read Φc ∘ D.chart) ∘ dilation c) (closure half))
    (ha : Lift H (localCoord D.chart) a) (ha' : Lift H (localCoord (image Φc D).chart) a') :
    ∃ K : ℝ, ∀ z ∈ H, I.diskTurn (localCoord (image Φc D).chart z) + a' z =
      J.diskTurn (localCoord D.chart ((c : ℂ) * z)) + a ((c : ℂ) * z) + K := by
  obtain ⟨tI, -⟩ := N79_1Lwc.diskTurn_spec g.markI
  obtain ⟨tJ, -⟩ := N79_1Lwc.diskTurn_spec g.markJ
  obtain ⟨dI, -⟩ := N78_Member.diskLift_spec I g.markI
  obtain ⟨dJ, -⟩ := N78_Member.diskLift_spec J g.markJ
  obtain ⟨cJ, bJ⟩ := Rdg.chart_conf hD
  obtain ⟨cI, bI⟩ := Rdg.chart_conf hD'
  have oH : IsOpen H := hWin.isOpen
  have oS : ∀ K : AnnularCut, IsOpen K.openStrip := fun K => N79_2.isOpen_strip K.modulus
  have mI : ∀ z ∈ H, localCoord (image Φc D).chart z ∈ I.openStrip := fun z hz => Rdg.disk_strip hD' (bI.mapsTo hz)
  have mJ : ∀ z ∈ H, localCoord D.chart z ∈ J.openStrip := fun z hz => Rdg.disk_strip hD (bJ.mapsTo hz)
  have sc : ContinuousOn (fun z : ℂ => (c : ℂ) * z) H := (continuous_const.mul continuous_id).continuousOn
  have sm : MapsTo (fun z : ℂ => (c : ℂ) * z) H H := fun z hz => scale_H hc hz
  set F : ℂ → ℂ := fun z => I.diskLift (localCoord (image Φc D).chart z) with hF
  have e1 : ∀ z ∈ H, HasDerivAt F (deriv I.diskLift (localCoord (image Φc D).chart z) * deriv (localCoord (image Φc D).chart) z) z := fun z hz =>
    ((dI.differentiableAt ((oS I).mem_nhds (mI z hz))).hasDerivAt).comp z ((cI.differentiableAt (oH.mem_nhds hz)).hasDerivAt)
  have e2 : ∀ z ∈ H, HasDerivAt F ((c : ℂ) * (deriv J.diskLift (localCoord D.chart ((c : ℂ) * z)) * deriv (localCoord D.chart) ((c : ℂ) * z))) z := fun z hz => by
    have h1 : HasDerivAt (fun z => J.diskLift (localCoord D.chart z))
        (deriv J.diskLift (localCoord D.chart ((c : ℂ) * z)) * deriv (localCoord D.chart) ((c : ℂ) * z)) ((c : ℂ) * z) :=
      ((dJ.differentiableAt ((oS J).mem_nhds (mJ _ (sm hz)))).hasDerivAt).comp _ ((cJ.differentiableAt (oH.mem_nhds (sm hz))).hasDerivAt)
    have h2 : HasDerivAt (fun z : ℂ => (c : ℂ) * z) (c : ℂ) z := by simpa using (hasDerivAt_id z).const_mul (c : ℂ)
    have h3 := h1.comp z h2
    rw [mul_comm] at h3
    refine h3.congr_of_eventuallyEq (eventually_of_mem (oH.mem_nhds hz) fun y hy => ?_)
    show I.diskLift _ = J.diskLift _
    rw [coord_rel hcl hD hc he hy]
    exact Root79Tail.lifts_eq g _ (mJ _ (sm hy))
  have l1 : ∀ z ∈ H, ArgOf (I.diskTurn (localCoord (image Φc D).chart z) + a' z) (deriv F z) := fun z hz => by
    rw [(e1 z hz).deriv]; exact N27_1.Q025.argOf_mul (tI.2 _ (mI z hz)) (ha'.2 z hz)
  have l2 : ∀ z ∈ H, ArgOf (J.diskTurn (localCoord D.chart ((c : ℂ) * z)) + a ((c : ℂ) * z)) (deriv F z) := fun z hz => by
    rw [(e2 z hz).deriv]; exact N27_1.argOf_smul hc (N27_1.Q025.argOf_mul (tJ.2 _ (mJ _ (sm hz))) (ha.2 _ (sm hz)))
  have c1 : ContinuousOn (fun z => I.diskTurn (localCoord (image Φc D).chart z) + a' z) H := (tI.1.comp cI.continuousOn mI).add ha'.1
  have c2 : ContinuousOn (fun z => J.diskTurn (localCoord D.chart ((c : ℂ) * z)) + a ((c : ℂ) * z)) H :=
    (tJ.1.comp (cJ.continuousOn.comp sc sm) fun z hz => mJ _ (sm hz)).add (ha.1.comp sc sm)
  have i0 : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  obtain ⟨n, hn⟩ := N27_3.argOf_sub (l1 _ i0) (l2 _ i0)
  refine ⟨n * fullTurn, fun z hz => ?_⟩
  refine N5_3LiftBase.arg_lifts_eqOn (convex_halfSpace_im_gt 0).isPreconnected c1 (c2.add (continuousOn_const (c := (n * fullTurn : ℝ)))) l1
    (fun z hz => ?_) i0 (sub_eq_iff_eq_add'.1 hn) hz
  have h := l2 z hz
  show ArgOf (J.diskTurn (localCoord D.chart ((c : ℂ) * z)) + a ((c : ℂ) * z) + n * fullTurn) _
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  unfold cis
  have : (((J.diskTurn (localCoord D.chart ((c : ℂ) * z)) + a ((c : ℂ) * z) + n * fullTurn : ℝ) : ℂ) * Complex.I) =
      ((J.diskTurn (localCoord D.chart ((c : ℂ) * z)) + a ((c : ℂ) * z) : ℝ) : ℂ) * Complex.I + n * (2 * π * Complex.I) := by
    unfold fullTurn; push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The two readings of the field** agree up to the scaling and a constant. -/
theorem read_rel (R : Rest I J A B C T Φ Φc) (hD : D ∈ J.disks C true) (hD' : image Φc D ∈ I.disks B true) (hc : 0 < c) (hci : 0 < c⁻¹)
    (he : EqOn (image Φc D).chart ((read Φc ∘ D.chart) ∘ dilation c) (closure half))
    (ha : Lift H (localCoord D.chart) a) (ha' : Lift H (localCoord (image Φc D).chart) a') :
    ∃ K : ℝ, ∀ h : Fld I.window, readDisk p I true (image Φc D) a' h =
      shift (dilField hci (readDisk p J true D a (restrictField J.window h))) K := by
  have g := R.grown
  obtain ⟨K, hK⟩ := turn_rel g R.closes hD hD' hc he ha ha'
  obtain ⟨-, hmap, -⟩ := g.reads
  obtain ⟨cJ, bJ⟩ := Rdg.chart_conf hD
  have mJ : ∀ z ∈ H, localCoord D.chart z ∈ J.openStrip := fun z hz => Rdg.disk_strip hD (bJ.mapsTo hz)
  have eE : ∀ w ∈ J.openStrip, E I (Φ w) = E J w := fun w hw => congrArg value (hmap w hw).2
  have hle : J.window ≤ I.window := by
    show points J.window ⊆ points I.window
    rw [N79_1Lwc.window_eq g.markJ]
    rintro _ ⟨w, hw, rfl⟩
    rw [← eE w hw.1]
    exact maps_window g.markI (hmap w hw.1).1
  set f : ℂ → ℂ := fun z => E J (localCoord D.chart z) with hf
  have f1 : DifferentiableOn ℂ f (points hWin) := ((map_facts g.markJ).1.mono (Rdg.disk_strip hD)).comp cJ bJ.mapsTo
  have f2 : InjOn f (points hWin) := (inj_disk R hD).comp bJ.injOn bJ.mapsTo
  have f3 : MapsTo f (points hWin) (points J.window) := ((maps_window g.markJ).mono_left (Rdg.disk_strip hD)).comp bJ.mapsTo
  have f4 : ContinuousOn (Rdg.add p J true D a) (points hWin) := Rdg.cont_of (Rdg.add_harm g.markJ hD ha)
  have s1 : DifferentiableOn ℂ (fun z : ℂ => (c : ℂ) * z) (points hWin) := by fun_prop
  have s2 : InjOn (fun z : ℂ => (c : ℂ) * z) (points hWin) := fun x _ y _ h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hc.ne') h
  have s3 : MapsTo (fun z : ℂ => (c : ℂ) * z) (points hWin) (points hWin) := fun z hz => scale_H hc hz
  refine ⟨-chi p.q * K, fun h => ?_⟩
  have e1 : dilField hci (readDisk p J true D a (restrictField J.window h)) =
      pullAdd hWin (fun z => f ((c : ℂ) * z)) (fun z => Rdg.add p J true D a ((c : ℂ) * z)) h := by
    rw [N5_3Fin.dilField_pull hc hci, ← N21_2.pullAdd_id_restrict hle]
    show pullAdd hWin _ _ (pullAdd hWin f (Rdg.add p J true D a) _) = _
    rw [N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) hle continuousOn_const f1 f2 f3 f4]
    refine (N4_6FieldCompose.pullAdd_comp (U := I.window) (V := hWin) (W := hWin) (f1 : DifferentiableOn ℂ (id ∘ f) _) f2 (fun z hz => hle (f3 hz))
        ((continuousOn_const (c := (0 : ℝ))).add f4) s1 s2 s3 continuousOn_const h).trans ?_
    exact N14_1.pullAdd_congrOn (fun z _ => rfl) (fun z _ => by simp) h
  have t1 : DifferentiableOn ℂ (fun z => f ((c : ℂ) * z)) (points hWin) := f1.comp s1 s3
  have e2 := N21_2Fin.pullAdd_shift (U := I.window) (V := hWin) (f := fun z => f ((c : ℂ) * z)) (g := fun z => Rdg.add p J true D a ((c : ℂ) * z))
    (g' := fun z => Rdg.add p J true D a ((c : ℂ) * z) - chi p.q * K) t1 (f2.comp s2 s3) (fun z hz => hle (f3 (s3 hz))) (f4.comp s1.continuousOn s3)
    0 (chi p.q * K) (fun z _ => rfl) h
  rw [N25_2Pin.shift_zero, zero_sub] at e2
  rw [e1, neg_mul, ← e2]
  refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) h
  · show E I (localCoord (image Φc D).chart z) = E J (localCoord D.chart ((c : ℂ) * z))
    rw [coord_rel R.closes hD hc he hz]; exact eE _ (mJ _ (scale_H hc hz))
  · have h1 := hK z hz
    have h2 : I.diskLift (localCoord (image Φc D).chart z) = J.diskLift (localCoord D.chart ((c : ℂ) * z)) := by
      rw [coord_rel R.closes hD hc he hz]; exact Root79Tail.lifts_eq g _ (mJ _ (scale_H hc hz))
    show -AnnularCut.γ p*(I.diskLift _).im - chi p.q*I.diskTurn _ - chi p.q*a' z + (if true then p.d else 0) =
      -AnnularCut.γ p*(J.diskLift _).im - chi p.q*J.diskTurn _ - chi p.q*a ((c : ℂ) * z) + (if true then p.d else 0) - chi p.q * K
    rw [h2]
    linear_combination -chi p.q * h1

end Read

end IGBlueprint.Lib.N79_1Dmg
