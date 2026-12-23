import IGBlueprint.Lib.N34_5FinPrj
import IGBlueprint.Lib.N29_12FinTest

/-!
# Node 34.5, step `EdgeStep`: general facts

`cn`: the representative of a reduced field on a window. `recovers_code`: a variable which is determined by a variable with an injective
measurable code is read from it. `pf_aem`: the past and the field off the disk are measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5Fin.Edg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N34_5FinPrj

section Code

variable {Ω C Y S S' : Type} [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace Y] [MeasurableSpace S] [StandardBorelSpace S]
  [MeasurableSpace S'] [StandardBorelSpace S'] {P : Measure Ω}

/-- **Reading through codes.** -/
theorem recovers_code [Nonempty Y] {a : Y → S'} {b : S' → Y} (ha : Measurable a) (hb : Measurable b) (hba : ∀ y, b (a y) = y)
    {c : C → S} (hc : Measurable c) (hci : Function.Injective c) [IsFiniteMeasure P] (hP : StdAe P) {F : Ω → C}
    (hF : AEMeasurable F P) {G : Ω → Y} (hG : AEMeasurable G P) {D : Set Ω} (hD : ∀ᵐ x ∂P, x ∈ D)
    (h : ∀ x ∈ D, ∀ y ∈ D, F x = F y → G x = G y) : Recovers P F G := by
  obtain ⟨-, f, hf, he⟩ := N32_3Fin.recovers_inj ha hb hba hP (hc.comp_aemeasurable hF) hG hD fun x hx y hy hxy =>
    h x hx y hy (hci hxy)
  exact ⟨hF, f ∘ c, hf.comp hc, he⟩

end Code

section Rep

variable {B : Window} {r : ℝ}

/-- The representative of a class. -/
def cn (r : ℝ) (k : Fld B) : Fld B := shift k (-(⌊k (unitTest B) / r⌋ * r))

theorem fld_empty (hB : ¬ (points B).Nonempty) (k k' : Fld B) : k = k' := by
  refine N25_2.fld_ext fun φ => ?_
  have : φ = 0 := by
    ext z
    exact image_eq_zero_of_notMem_tsupport fun h => hB ⟨z, φ.tsupport_subset h⟩
  rw [this, map_zero, map_zero]

theorem cn_shift (hr : 0 < r) (k : Fld B) (j : ℤ) : cn r (shift k (j * r)) = cn r k := by
  by_cases hB : (points B).Nonempty
  · unfold cn
    have h1 : ⌊(shift k (j * r)) (unitTest B) / r⌋ = ⌊k (unitTest B) / r⌋ + j := by
      rw [N25_2Pin.shift_apply, N25_2Pin.mass_unitTest hB, mul_one, add_div, mul_div_cancel_right₀ _ hr.ne', Int.floor_add_intCast]
    rw [h1]
    refine N25_2.fld_ext fun φ => ?_
    simp only [N25_2Pin.shift_apply]
    push_cast; ring
  · exact fld_empty hB _ _

theorem reduce_cn (k : Fld B) : reduceField r (cn r k) = reduceField r k :=
  (Quot.sound ⟨-⌊k (unitTest B) / r⌋, by unfold cn; push_cast; ring_nf⟩ : reduceField r k = reduceField r (cn r k)).symm

theorem meas_shift : Measurable fun x : Fld B × ℝ => shift x.1 x.2 := by
  refine N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [N25_2Pin.shift_apply]
  exact ((N2_3R.measurable_fld_iff.1 measurable_id φ).comp measurable_fst).add (measurable_snd.mul_const _)

theorem meas_cn : Measurable (cn (B := B) r) := by
  have h1 : Measurable fun k : Fld B => k (unitTest B) := N2_3R.measurable_fld_iff.1 measurable_id _
  have h2 : Measurable fun k : Fld B => -((⌊k (unitTest B) / r⌋ : ℝ) * r) :=
    (((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (h1.div_const r).floor).mul_const r).neg
  exact meas_shift.comp (measurable_id.prodMk h2)

/-- The representative as a function of the class. -/
def cq (hr : 0 < r) : ModField B r → Fld B := Quot.lift (cn r) fun k k' ⟨j, hj⟩ => by rw [hj, cn_shift hr]

theorem meas_cq (hr : 0 < r) : Measurable (cq (B := B) hr) := fun _ hs => meas_cn hs

theorem cq_inj (hr : 0 < r) : Function.Injective (cq (B := B) hr) := by
  intro x y h
  obtain ⟨k, rfl⟩ := Quot.exists_rep x
  obtain ⟨k', rfl⟩ := Quot.exists_rep y
  have h1 : cn r k = cn r k' := h
  exact (reduce_cn k).symm.trans ((congrArg (reduceField r) h1).trans (reduce_cn k'))

/-- The code of a patch and a class. -/
def cd (hr : 0 < r) (x : Patch × ModField B r) : N2_3.PCode × Fld B := (N2_3.pcode x.1, cq hr x.2)

theorem meas_cd (hr : 0 < r) : Measurable (cd (B := B) hr) :=
  (N2_3.measurable_pcode.comp measurable_fst).prodMk ((meas_cq hr).comp measurable_snd)

theorem cd_inj (hr : 0 < r) : Function.Injective (cd (B := B) hr) := fun x y h => by
  have h1 : N2_3.pcode x.1 = N2_3.pcode y.1 := congrArg Prod.fst h
  exact Prod.ext (by rw [← N2_3.pdec_pcode x.1, h1, N2_3.pdec_pcode]) (cq_inj hr (congrArg Prod.snd h))

end Rep

/-! ### The mark -/

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {e : PlaneField → Inward} {g : ℕ → PlaneField → ℤ}

/-- **The past and the field off the disk are measurable.** -/
theorem pf_aem (B : Base k u q L R) (hE : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) (j : ℕ) :
    AEMeasurable (pf k u q L R j) (lawAt k u q j) := by
  obtain ⟨α, β, M, O, hα, hβ, H, hv⟩ := prep B hE j
  obtain ⟨G, hG, hGe⟩ := left_patch B hE j (hv.mono fun _ h1 h2 => (h1 h2).2)
  exact ((hG.comp_aemeasurable (N32_3FinSp.seen_aem H.readA H.meas)).mono_ac (law_ac j)).congr
    ((ae_act B j).2 (hGe.mono fun h a1 a2 => (a1 a2).symm))

theorem sec_aem (B : Base k u q L R) (hE : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) (j : ℕ) :
    AEMeasurable (sec k L j) (plaw (sd k)) := by
  obtain ⟨α, β, M, O, hα, hβ, H, hv⟩ := prep B hE j
  exact H.meas

theorem lev_aem (S : Setup k u q L R e g) (j : ℕ) : AEMeasurable (lev k q e j) (plaw (sd k)) :=
  S.mble.A.comp_aemeasurable (aemeasurable_id.prodMk (aem_through S.toBase (q j)))

/-- An earlier mark gives a point off the disk. -/
theorem off_ne {L R : ℕ → Ray} {c : Contour} {e : Inward} (hS : Sites q u) (hG : Geo k q L R c) (hF : Fine k u q L R c e) {j : ℕ}
    (hj : c.through (q j) < c.through u) : ∃ p, p ∉ closure (e.survivor (c.through (q j))) := by
  obtain ⟨E, E', W, F, -, -⟩ := hG.world
  have hv := mem_range_self (f := q) j
  obtain ⟨d, hd⟩ := W.alt _ hv
  obtain ⟨_, hi, _, ⟨i, rfl⟩, rfl⟩ := F.thru.dense.inter_open_nonempty (Iio (c.through (q j))) isOpen_Iio nonempty_Iio
  have h1 : q i ∈ points (c.openSide (q j) .left) := by
    rw [(N32_3Fin.sideStep k E E' _ W hS.dy c _ F _ hv d hd).1]
    exact lf_of_lt W (mem_range_self i) hv hd ((F.thru.lt _ (mem_range_self i) _ hv).2 hi)
  obtain ⟨x, hx, he⟩ := hF.prj_comp hG j hj
  have h6 : points ((lns k (L j) (R j) (q j) u).window (q j)) ⊆ points (c.openSide (q j) .right) := by
    rw [he]; exact connectedComponentIn_subset _ _
  refine ⟨q i - u, fun hc => ?_⟩
  have h7 : q i ∈ closure (points ((lns k (L j) (R j) (q j) u).window (q j))) := by
    have h8 := mem_closure_image (f := fun x => x + u) (by fun_prop) hc
    rw [sub_add_cancel] at h8
    refine closure_mono ?_ h8
    rintro _ ⟨y, hy, rfl⟩
    rw [hF.prj_surv j hj] at hy
    exact hy
  exact ((hG.prj_disj hS j).closure_right (c.openSide (q j) .left).isOpen).le_bot ⟨h1, closure_mono h6 h7⟩

end IGBlueprint.Lib.N34_5Fin.Edg
