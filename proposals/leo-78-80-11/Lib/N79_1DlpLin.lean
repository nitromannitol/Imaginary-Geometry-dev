import IGBlueprint.Lib.N79_1Edge
import IGBlueprint.Lib.N6_4Sup
import IGBlueprint.Lib.N42_1FinOrder
import IGBlueprint.Lib.N62_6FinGst
import IGBlueprint.Lib.N79_1DlpPok

/-!
# Node 79.1, change of coordinates in a pocket: the clock of an edge line

An edge line of a cut is a half-plane chord `c` from the root `x`, stopped at its exit from the half disc and turned into the strip. `line_clock`: it is run by
an increasing clock of `c`. `after`: just after a point of the edge line the chord is the edge line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Dlp

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open IGBlueprint.Lib.N79_1Edge (halfD rot)

/-- The strip point of the point `z` of the half plane at the root height `x`. -/
def toS (x : ℝ) (z : ℂ) : ℂ := -Complex.I * (z + ((-x : ℝ) : ℂ))

theorem toS_real (x y : ℝ) : toS x (y : ℂ) = ((x - y : ℝ) : ℂ) * Complex.I := by unfold toS; push_cast; ring

theorem toS_re (x : ℝ) (z : ℂ) : (toS x z).re = z.im := by simp [toS]

theorem toS_im (x : ℝ) (z : ℂ) : (toS x z).im = x - z.re := by simp [toS]; ring

theorem toS_inj (x : ℝ) : Function.Injective (toS x) := fun z w h =>
  add_right_cancel (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h)

theorem toS_dist (x : ℝ) (z w : ℂ) : ‖toS x z - toS x w‖ = ‖z - w‖ := by
  rw [show toS x z - toS x w = -Complex.I * (z - w) by unfold toS; ring, norm_mul, norm_neg, Complex.norm_I, one_mul]

/-- The edge line of a chord. -/
def edgeOf (c : Curve) (x m ε : ℝ) : Curve :=
  ((c.map (translate ((-x : ℝ) : ℂ))).through (halfD m ε)ᶜ).map (fun y => pt (-Complex.I * value y))

/-- What the clock `κ` of an edge line `E` does. -/
structure LClk (c E : Curve) (x : ℝ) (κ : ℝ → ℝ) : Prop where
  cont : ContinuousOn κ (Icc 0 1)
  mono : StrictMonoOn κ (Icc 0 1)
  maps : MapsTo κ (Icc 0 1) (Icc 0 1)
  zero : κ 0 = 0
  fin : ∀ v ∈ Icc (0:ℝ) 1, c.run (κ v) = pt (value (c.run (κ v)))
  run : ∀ v ∈ Icc (0:ℝ) 1, E.run v = pt (toS x (value (c.run (κ v))))

theorem line_clock {c : Curve} (hc : Good c) {x m ε : ℝ} (hx : |(-x) + m| < ε) {q : Sph}
    (one : ∃ v ∈ Icc (0:ℝ) 1, (edgeOf c x m ε).run v = q ∧ ∀ t ∈ Icc (0:ℝ) 1, (edgeOf c x m ε).run t = q → t = v) :
    ∃ κ, LClk c (edgeOf c x m ε) x κ := by
  set a : ℂ := ((-x : ℝ) : ℂ) with ha
  set L := c.map (translate a) with hL
  have Ls : L.Simple := N62_6Fin.simple_trn hc.1 a
  have tc : Continuous (translate a) := N5_2.continuous_translate a
  have ti : Function.Injective (translate a) := N5_2L.translate_injective a
  obtain ⟨φ, φm, -, φs, φ0, φ1, φr, -⟩ := N6_4.exists_map_clock (c := c) (F := translate a) isCompact_univ (subset_univ _) tc.continuousOn ti.injOn
    (N6_4.not_subsingleton_of_simple hc.1)
  set S : Set Sph := (halfD m ε)ᶜ with hS
  set τ := L.firstTime S with hτ
  have τI : τ ∈ unitInterval :=
    ⟨le_csInf ⟨1, mem_insert _ _⟩ (by rintro y (rfl | hy); exacts [zero_le_one, hy.1.1]),
      csInf_le ⟨0, by rintro y (rfl | hy); exacts [zero_le_one, hy.1.1]⟩ (mem_insert _ _)⟩
  set M := L.through S with hM
  have Mr : ∀ s ∈ unitInterval, M.run s = L.run (τ * s) := fun s hs => N1_1.part_run L τI hs
  have L0 : L.run 0 = pt ((-x : ℝ) : ℂ) := by
    have h := φr 0
    rw [φ0] at h
    refine h.trans ?_
    show translate a (c.run 0) = _
    rw [show c.run 0 = pt 0 from hc.2.1]
    show pt (0 + a) = _
    rw [zero_add]
  have Mfin : ∀ t ∈ unitInterval, M.run t ≠ OnePoint.infty := fun t ht =>
    N79_1Edge.ne_infty_of_mem (N79_1Edge.through_mem (C := L) hx (by
      show M.run 0 = _
      rw [Mr 0 ⟨le_rfl, zero_le_one⟩, mul_zero]; exact L0) t ht)
  have E1 : edgeOf c x m ε = M.map rot := N79_1Edge.map_eq_rot Mfin
  have τ0 : 0 < τ := by
    refine lt_of_le_of_ne τI.1 fun h => ?_
    obtain ⟨v, hv, hq, h2⟩ := one
    have const : ∀ t ∈ Icc (0:ℝ) 1, (edgeOf c x m ε).run t = rot (pt ((-x : ℝ) : ℂ)) := by
      intro t ht
      have h3 : ∀ u ∈ Icc (0:ℝ) 1, M.run u = pt ((-x : ℝ) : ℂ) := fun u hu => by rw [Mr u hu, ← h, zero_mul, L0]
      have h4 : M.map rot = Curve.const (rot (pt ((-x : ℝ) : ℂ))) :=
        (N62_7Fin.ofFun_congr (g := fun _ => rot (pt ((-x : ℝ) : ℂ))) (f := rot ∘ M.run) continuousOn_const fun u hu => congrArg rot (h3 u hu).symm)
      rw [E1, h4]; exact N42_1Fin.const_run _ t ht
    have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have e : ∀ t ∈ Icc (0:ℝ) 1, t = v := fun t ht => h2 t ht (by
      rw [const t ht, ← const v hv]; exact hq)
    exact zero_ne_one ((e 0 z).trans (e 1 o).symm)
  have Ms : M.Simple := N4_5B.simple_part Ls le_rfl τ0 τI.2
  obtain ⟨ψ, ψm, ψs, ψ0, ψ1, ψr⟩ := N79_1Edge.exists_rot_clock Ms
  set Oφ := φm.orderIsoOfSurjective φ φs with hOφ
  set Oψ := ψm.orderIsoOfSurjective ψ ψs with hOψ
  set mul : unitInterval → unitInterval := fun u => ⟨τ * u, unitInterval.mul_mem τI u.2⟩ with hmul
  have mulm : StrictMono mul := fun u v h => show τ * (u:ℝ) < τ * v from mul_lt_mul_of_pos_left h τ0
  have mulc : Continuous mul := Continuous.subtype_mk (by fun_prop) _
  set κ' : unitInterval → unitInterval := fun v => Oφ.symm (mul (Oψ.symm v)) with hκ'
  have κm : StrictMono κ' := Oφ.symm.strictMono.comp (mulm.comp Oψ.symm.strictMono)
  have κc : Continuous κ' := Oφ.symm.continuous.comp (mulc.comp Oψ.symm.continuous)
  have key : ∀ v : unitInterval, (edgeOf c x m ε).run v = rot (translate a (c.run (κ' v))) ∧ translate a (c.run (κ' v)) ≠ OnePoint.infty := by
    intro v
    have h1 : ψ (Oψ.symm v) = v := Oψ.apply_symm_apply v
    have h2 : φ (κ' v) = mul (Oψ.symm v) := Oφ.apply_symm_apply _
    have h3 := ψr (Oψ.symm v)
    rw [h1, Mr _ (Oψ.symm v).2] at h3
    have h4 := φr (κ' v)
    rw [h2] at h4
    change L.run (τ * (Oψ.symm v : unitInterval)) = _ at h4
    refine ⟨by rw [E1, h3, h4], ?_⟩
    rw [← h4, ← Mr _ (Oψ.symm v).2]; exact Mfin _ (Oψ.symm v).2
  refine ⟨fun v => κ' (projIcc 0 1 zero_le_one v), ?_, ?_, fun v _ => (κ' _).2, ?_, ?_, ?_⟩
  · exact (continuous_subtype_val.comp (κc.comp continuous_projIcc)).continuousOn
  · intro u hu v hv huv
    show ((κ' _ : unitInterval) : ℝ) < κ' _
    rw [projIcc_of_mem _ hu, projIcc_of_mem _ hv]
    exact κm huv
  · show ((κ' (projIcc 0 1 zero_le_one 0) : unitInterval) : ℝ) = 0
    rw [projIcc_left]
    have h1 : Oψ.symm 0 = 0 := by rw [OrderIso.symm_apply_eq]; exact ψ0.symm
    have h2 : mul 0 = 0 := Subtype.ext (mul_zero _)
    have h3 : Oφ.symm 0 = 0 := by rw [OrderIso.symm_apply_eq]; exact φ0.symm
    show ((Oφ.symm (mul (Oψ.symm 0)) : unitInterval) : ℝ) = 0
    rw [h1, h2, h3]; rfl
  all_goals
    intro v hv
    beta_reduce
    rw [projIcc_of_mem _ hv]
    obtain ⟨k1, k2⟩ := key ⟨v, hv⟩
    have fin : c.run (κ' ⟨v, hv⟩) ≠ pole := fun h => k2 (by rw [h]; rfl)
  · exact (N17_2Chart.pt_value fin).symm
  · rw [show (edgeOf c x m ε).run v = _ from k1]
    conv_lhs => rw [← N17_2Chart.pt_value fin]
    rfl

variable {c E : Curve} {x : ℝ} {κ : ℝ → ℝ}

/-- The point of the chord at a point of the edge line. -/
theorem LClk.at_real (h : LClk c E x κ) {v tp : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (e : E.run v = pt ((tp:ℂ) * Complex.I)) :
    c.run (κ v) = realPt (x - tp) := by
  have h1 := h.run v hv
  rw [e, ← show toS x ((x - tp : ℝ) : ℂ) = (tp:ℂ) * Complex.I by rw [toS_real]; simp] at h1
  rw [h.fin v hv, ← toS_inj x (OnePoint.coe_injective h1)]; rfl

/-- Just after a point of the edge line the chord is the edge line. -/
theorem LClk.after (h : LClk c E x κ) {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∃ r > (0:ℝ), ∀ s ∈ Ico (κ v) (κ v + r), ∃ u ∈ Ico v (v + η), u ∈ Icc (0:ℝ) 1 ∧ κ u = s := by
  set w := min 1 (v + η/2) with hw
  have vw : v < w := lt_min hv.2 (by linarith)
  have w1 : w ≤ 1 := min_le_left _ _
  have sub : Icc v w ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hv.1 w1
  have lt : κ v < κ w := h.mono (sub (left_mem_Icc.2 vw.le)) (sub (right_mem_Icc.2 vw.le)) vw
  refine ⟨κ w - κ v, sub_pos.2 lt, fun s hs => ?_⟩
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc vw.le (h.cont.mono sub) ⟨hs.1, by linarith [hs.2]⟩
  exact ⟨u, ⟨hu.1, by have := hu.2.trans (min_le_right _ _); linarith⟩, sub hu, e⟩

end IGBlueprint.Lib.N79_1Dlp
