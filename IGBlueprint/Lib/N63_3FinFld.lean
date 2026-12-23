import IGBlueprint.Lib.N63_3FinStr
import IGBlueprint.Lib.N63_6FinTpg
import IGBlueprint.Lib.N63_6FinSde
import IGBlueprint.Lib.N44_2FinTgt
import IGBlueprint.Lib.N63_1FinFdh

/-!
# Node 63.3: the field of a copy, read in other coordinates

`Rdg χ φ F g h`: the field `g` of the half-plane is the field `h` at the angle `φ`, read through the conformal map `F`. `Rdg.comp`, `Rdg.turn`,
`Rdg.flp`: the rules. **`nlyr_rdg`**: the field of the copy `j` is the field of the arrival read through `nmap a j`. `out_rdg`, `lens_rdg`: the
exchange and a lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit viewed width_pos)
open IGBlueprint.Lib.N59_2Fin (hf)
open IGBlueprint.Lib.N63_6Fin (flp sg sg_im sg_lift flp_read lyr toRight_pt)
open IGBlueprint.Lib.N63_1Fin (sh_sh Ji)
open IGBlueprint.Lib.N36_2Fin (prj arl)
open IGBlueprint.Lib.N44_2Fin (psi)

variable {U V : Window} {χ φ φ' : ℝ} {F G : ℂ → ℂ} {f g : HField} {h : Fld U}

/-- **The field `g` is the field `h` at the angle `φ`, read through `F`.** -/
structure Rdg (χ φ : ℝ) (F : ℂ → ℂ) (g : HField) (h : Fld U) : Prop where
  hol : DifferentiableOn ℂ F H
  inj : InjOn F H
  maps : MapsTo F H (points U)
  ex : ∃ A, Lift H F A ∧ g = coordField hWin F A χ (shift h (φ * χ))

theorem c_mul {A : ℂ → ℝ} (h : ContinuousOn A H) (χ : ℝ) : ContinuousOn (fun z => -χ * A z) (points hWin) := continuousOn_const.mul h

theorem Rdg.comp (h1 : Rdg χ φ F g f) (h2 : Rdg χ φ' G f h) : Rdg χ (φ + φ') (G ∘ F) g h := by
  obtain ⟨A, hA, e1⟩ := h1.ex
  obtain ⟨B, hB, e2⟩ := h2.ex
  refine ⟨h2.hol.comp h1.hol h1.maps, h2.inj.comp h1.inj h1.maps, h2.maps.comp h1.maps, _, N6_4Fin.lift_comp N29_7Fin.H_open h2.hol h1.hol h1.maps hB hA, ?_⟩
  rw [e1, e2]
  unfold coordField
  rw [← N21_2.pullAdd_shift_window (U := U) (V := hWin) h2.hol h2.inj h2.maps (c_mul hB.1 χ), sh_sh,
    N4_6FieldCompose.pullAdd_comp (U := U) (V := hWin) (W := hWin) h2.hol h2.inj h2.maps (c_mul hB.1 χ) h1.hol h1.inj h1.maps (c_mul hA.1 χ),
    show φ' * χ + φ * χ = (φ + φ') * χ by ring]
  exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z _ => by ring) _

theorem Rdg.turn (h1 : Rdg χ φ F g h) (m : ℤ) : Rdg χ (φ + m * (2 * π)) F g h := by
  obtain ⟨A, hA, e1⟩ := h1.ex
  refine ⟨h1.hol, h1.inj, h1.maps, fun z => A z + m * (2 * π), ⟨hA.1.add continuousOn_const, fun z hz => ⟨(hA.2 z hz).1, ?_⟩⟩, ?_⟩
  · rw [N34_5FinDsk.cis_turn]; exact (hA.2 z hz).2
  rw [e1]
  unfold coordField
  have e := N21_2Fin.pullAdd_shift (V := hWin) (U := U) h1.hol h1.inj h1.maps (g := fun z => -χ * A z) (g' := fun z => -χ * (A z + m * (2 * π)))
    (c_mul hA.1 χ) (m * (2 * π) * χ) (m * (2 * π) * χ) (fun z _ => by ring) (shift h (φ * χ))
  rw [sub_self, N25_2Pin.shift_zero, sh_sh] at e
  rw [← e]
  congr 2; ring

theorem Rdg.congr (h1 : Rdg χ φ F g h) (e : EqOn G F H) : Rdg χ φ G g h := by
  obtain ⟨A, hA, e1⟩ := h1.ex
  exact ⟨h1.hol.congr e, h1.inj.congr e.symm, h1.maps.congr e.symm, A, N6_4Fin.lift_congr hA e,
    e1.trans (N14_1.pullAdd_congrOn (fun _ hz => (e hz).symm) (fun _ _ => rfl) _)⟩

theorem lift_id : Lift H (fun z : ℂ => z) fun _ => 0 := ⟨continuousOn_const, fun z _ => by
  rw [show deriv (fun z : ℂ => z) z = 1 from deriv_id z]; exact ⟨one_ne_zero, by simp [cis]⟩⟩

theorem coord_id (χ : ℝ) (g : HField) : coordField hWin (fun z : ℂ => z) (fun _ => 0) χ g = g := by
  rw [show coordField hWin (fun z : ℂ => z) (fun _ => 0) χ g = pullAdd hWin (fun z => z) (fun _ => 0) g from
    N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun _ _ => by simp) g, N27_3Fin.pullAdd_self le_rfl]
  exact N21_2.restrictField_self g

theorem sg_psi (s : Side) {e : ℝ} {z : ℂ} (hz : z ∈ H) : sg s (psi (-e) (sg s z)) = psi (-(s.sign * e)) z := by
  have h1 : ∀ t : ℝ, z ≠ -((t : ℝ) : ℂ) := fun t => N44_2Fin.H_ne' hz
  have h2 : ∀ t : ℝ, sg s z ≠ -((t : ℝ) : ℂ) := fun t => N44_2Fin.H_ne' (show 0 < (sg s z).im by rw [sg_im]; exact hz)
  rw [N44_2Fin.psi_val (h1 _), N44_2Fin.psi_val (h2 _)]
  cases s
  · show -(starRingEnd ℂ) _ = _
    simp only [sg, Side.sign]
    simp only [map_div₀, map_mul, map_add, map_neg, Complex.conj_ofReal, Complex.conj_conj]
    push_cast
    rw [neg_div', neg_mul_neg, ← neg_div_neg_eq]
    congr 1 <;> ring
  · simp [sg, Side.sign]

/-- A shifted field. -/
theorem shift_rdg (χ φ : ℝ) (g : HField) : Rdg χ φ (fun z : ℂ => z) (shift g (φ * χ)) g :=
  ⟨differentiableOn_id, injOn_id _, fun _ hz => hz, _, lift_id, (coord_id χ _).symm⟩

theorem flp_shift (s : Side) (g : HField) (c : ℝ) : flp s (shift g c) = shift (flp s g) (s.sign * c) := by
  cases s
  · show N43_3Fin.flip (shift g c) = shift (N43_3Fin.flip g) (-1 * c)
    rw [N63_6Fin.flip_shift, neg_one_mul]
  · show shift g c = shift g (1 * c)
    rw [one_mul]

theorem sg_H (s : Side) {z : ℂ} (hz : z ∈ H) : sg s z ∈ H := by show 0 < (sg s z).im; rw [sg_im]; exact hz

theorem sg_sg (s : Side) (z : ℂ) : sg s (sg s z) = z := by cases s <;> simp [sg]

/-- **The mirror.** -/
theorem Rdg.flp (h1 : Rdg χ φ F g f) (s : Side) : Rdg χ (s.sign * φ) (fun z => sg s (F (sg s z))) (flp s g) (flp s f) := by
  obtain ⟨A, hA, e1⟩ := h1.ex
  have hs : ∀ z ∈ H, sg s z ∈ H := fun z hz => sg_H s hz
  have e0 : ∀ {a b : ℂ}, sg s a = sg s b → a = b := fun {a b} h => by rw [← sg_sg s a, h, sg_sg]
  refine ⟨(N63_6Fin.sg_diff s N29_7Fin.H_open h1.hol).mono hs, fun a ha b hb e => e0 (h1.inj (hs a ha) (hs b hb) (e0 e)), fun z hz => sg_H s (h1.maps (hs z hz)),
    _, sg_lift s N29_7Fin.H_open hs h1.hol hA, ?_⟩
  rw [e1, flp_read s h1.hol h1.inj h1.maps hA.1, flp_shift]
  congr 2; ring

/-- The move along the line. -/
theorem move_rdg (χ P : ℝ) (g : HField) : Rdg χ 0 (fun z => z + (P : ℂ)) (moveField hWin P 0 g) g := by
  refine ⟨differentiableOn_id.add_const _, fun a _ b _ e => add_right_cancel e, fun z hz => N63_1Fin.H_real hz P, fun _ => 0, ⟨continuousOn_const, fun z _ => ?_⟩, ?_⟩
  · have : deriv (fun z : ℂ => z + (P : ℂ)) z = 1 := by simp
    rw [this]; exact ⟨one_ne_zero, by simp [cis]⟩
  · rw [zero_mul, N25_2Pin.shift_zero]
    exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z _ => by simp) g

/-- The change of target. -/
theorem target_rdg (k : ℝ) {e : ℝ} (he : e ≠ 0) (g : HField) : Rdg (chi k) 0 (psi e) (targetField k e g) g := by
  refine ⟨N44_2Fin.psi_diff e, N44_2Fin.psi_injOn he, fun _ hz => N44_2Fin.psi_H he hz, _, N44_2Fin.targ_lift he, ?_⟩
  rw [zero_mul, N25_2Pin.shift_zero]; rfl

/-- The exchange. -/
theorem out_rdg (k : ℝ) (g : HField) : Rdg (chi k) (-π) Ji (centeredOut k g) (-g) := by
  refine ⟨N63_1Fin.Ji_diff, N63_1Fin.Ji_inj, N63_1Fin.Ji_map, fun z => -2 * z.arg, ⟨continuousOn_const.mul N50_2Fin.cont_arg, fun z hz => N63_1Fin.arg_J hz⟩, ?_⟩
  unfold coordField
  have e := N21_2Fin.pullAdd_shift (V := hWin) (U := hWin) N63_1Fin.Ji_diff N63_1Fin.Ji_inj N63_1Fin.Ji_map (g := fun z => chi k * (2 * z.arg - π))
    (g' := fun z => -chi k * (-2 * z.arg)) (continuousOn_const.mul ((continuousOn_const.mul N50_2Fin.cont_arg).sub continuousOn_const)) (-π * chi k) (-π * chi k)
    (fun z _ => by ring) (-g)
  rw [e, sub_self, N25_2Pin.shift_zero]; rfl

/-- A lens. -/
theorem lens_rdg {k : ℝ} (hk : 0 < k) {l : Lens} (hv : l.valid) (hi : InjOn l.project H) (u : ℂ) (h : PlaneField) :
    Rdg (chi k) 0 (prj l u) (l.unsigned k u h) h := by
  obtain ⟨W, -, D⟩ := N36_2Fin.lens_conf hv hi u
  refine ⟨D.fd, D.bij.injOn, fun _ _ => mem_univ _, _, ⟨D.acont, D.arg⟩, ?_⟩
  rw [zero_mul, N25_2Pin.shift_zero]
  exact N36_2Fin.uns_eq hk hv hi h

/-- **The field of a copy.** -/
theorem nlyr_rdg {a : Arrival} (S : Slit a.stem a.z a.x a.port a.seam) (j : ℕ) : Rdg (chi a.k) a.θ (localCoord (nmap a j)) (nlyr a j) a.h := by
  set s := a.chosen with hs
  have hw : a.width ≠ 0 := (width_pos S).ne'
  have hH : MapsTo (hf a.stem) H H := fun w hw => (S.ext_sub_H (S.bij.mapsTo hw)).1
  have r1 : Rdg (chi a.k) a.θ (hf a.stem) a.unzipped a.h :=
    ⟨(N59_2Fin.conf_at S.hy).1, S.bij.injOn, hH, _, (N63_6Fin.slit_lift S).1, rfl⟩
  have r2 := (move_rdg (chi a.k) (a.port s) a.unzipped).comp r1
  have r3 := r2.flp s
  have r4 := (shift_rdg (chi a.k) (((a.turns - j : ℕ) : ℤ) * (2 * π)) (viewed N43_3Fin.flip a s)).comp r3
  have e4 : shift (viewed N43_3Fin.flip a s) ((((a.turns - j : ℕ) : ℤ) : ℝ) * (2 * π) * chi a.k) = shift (viewed N43_3Fin.flip a s) (a.tilt j) := by
    congr 1; unfold Arrival.tilt period; push_cast; ring
  rw [e4] at r4
  have hF : ∀ z ∈ H, value (a.stem.hydroChart (pt (z + (a.port s : ℂ)))) = hf a.stem (z + (a.port s : ℂ)) := fun z _ => rfl
  have key : ∀ {G : ℂ → ℂ} {f : HField}, Rdg (chi a.k) (((a.turns - j : ℕ) : ℤ) * (2 * π) + s.sign * (0 + a.θ)) G f (flp s a.h) →
      Rdg (chi a.k) a.θ (fun z => sg s (G (sg s z))) (flp s f) a.h := fun {G f} r => by
    have r5 := r.flp s
    have e5 : flp s (flp s a.h) = a.h := by cases s; exacts [N63_6Fin.flp_flp _, rfl]
    rw [e5] at r5
    have e6 : a.θ = s.sign * (((a.turns - j : ℕ) : ℤ) * (2 * π) + s.sign * (0 + a.θ)) + ((s.select ((a.turns - j : ℕ) : ℤ) (-((a.turns - j : ℕ) : ℤ)) : ℤ) : ℝ) * (2 * π) := by
      cases s <;> simp [Side.sign, Side.select]
    rw [e6]; exact r5.turn _
  by_cases hj : j < a.turns
  · have r5 := key ((target_rdg a.k (neg_ne_zero.2 hw) (shift (viewed N43_3Fin.flip a s) (a.tilt j))).comp r4 |> fun r => by rwa [zero_add] at r)
    have e : flp s (targetField a.k (-a.width) (shift (viewed N43_3Fin.flip a s) (a.tilt j))) = nlyr a j := by
      have : lyr a j = targetField a.k (-a.width) (shift (viewed N43_3Fin.flip a s) (a.tilt j)) := ite_eq_left hj
      unfold nlyr; rw [← this, ← hs]; rfl
    rw [e] at r5
    refine r5.congr fun z hz => ?_
    show value ((nmap a j) (pt z)) = _
    unfold nmap
    rw [ite_eq_left hj]
    simp only [Function.comp_apply, sg_psi s hz, sg_sg]
    have e1 : targetMap (-(a.chosen.sign * a.width)) (pt z) = pt (psi (-(s.sign * a.width)) z) := by
      rw [N44_2Fin.psi_val (N44_2Fin.H_ne' hz), N44_2Fin.target_pt (N44_2Fin.H_ne' hz)]
    rw [e1]; rfl
  · have r5 := key r4
    have e : flp s (shift (viewed N43_3Fin.flip a s) (a.tilt j)) = nlyr a j := by
      have : lyr a j = shift (viewed N43_3Fin.flip a s) (a.tilt j) := ite_eq_right hj
      unfold nlyr; rw [← this, ← hs]; rfl
    rw [e] at r5
    refine r5.congr fun z hz => ?_
    show value ((nmap a j) (pt z)) = _
    unfold nmap
    rw [ite_eq_right hj]
    show hf a.stem (z + (a.port a.chosen : ℂ)) = _
    simp only [Function.comp_apply, sg_sg, hs]

end IGBlueprint.Lib.N63_3Fin
