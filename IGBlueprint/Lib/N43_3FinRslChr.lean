import IGBlueprint.Lib.N43_3FinRstDefs
import IGBlueprint.Lib.N43_3FinSli
import IGBlueprint.Lib.N42_1FinCutL

/-!
# Node 43.3, the field in the slit chart: one arc

`actual_eq`: the field in the slit chart is one pull-back of the field, by `cmp l` with the summand `add l k`.
`fiber_law`: if the characters of the field are the Gaussian ones of the complement of the arc, with a mean which is in the
slit chart the mean of the outgoing steps, then the field in the slit chart has the law of the outgoing word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Bornology
open scoped NNReal ENNReal Real
open QuantumZipper (Hbar)

namespace IGBlueprint.Lib.N43_3Fin.Rst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Conf gc)

/-! ### The Moebius part -/

/-- The inverse of `M` for a slit with the opening `o`. -/
def mob (o : ℝ) (v : ℂ) : ℂ := o + -(v + ((o⁻¹ : ℝ) : ℂ))⁻¹

theorem add_mem (r : ℝ) {v : ℂ} (hv : v ∈ H) : v + (r : ℂ) ∈ H := by
  show 0 < (v + (r : ℂ)).im
  simpa using (show 0 < v.im from hv)

theorem mob_mem (o : ℝ) {v : ℂ} (hv : v ∈ H) : mob o v ∈ H := by
  have h1 := N7_1F.J_mem (add_mem o⁻¹ hv)
  have h2 := add_mem o h1
  rwa [add_comm] at h2

theorem invM_coord (l : ArmSlit) {v : ℂ} (hv : v ∈ H) : localCoord l.invM v = mob l.opening v := by
  have h1 : (v + -((l.q : ℝ) : ℂ)) = v + ((l.opening⁻¹ : ℝ) : ℂ) := by unfold ArmSlit.q; push_cast; ring
  have h2 : v + ((l.opening⁻¹ : ℝ) : ℂ) ≠ 0 := fun h => by
    have h3 : 0 < (v + ((l.opening⁻¹ : ℝ) : ℂ)).im := add_mem _ hv
    rw [h] at h3; simp at h3
  show value (translate l.opening (dilation (-1) (invert (pt (v + -((l.q : ℝ) : ℂ)))))) = _
  rw [h1]
  have h4 : invert (pt (v + ((l.opening⁻¹ : ℝ) : ℂ))) = pt (v + ((l.opening⁻¹ : ℝ) : ℂ))⁻¹ := ite_eq_right h2
  rw [h4]
  show ((-1 : ℝ) : ℂ) * (v + ((l.opening⁻¹ : ℝ) : ℂ))⁻¹ + (l.opening : ℂ) = _
  unfold mob
  push_cast
  ring

theorem conf_mob (o : ℝ) : Conf (mob o) := by
  refine ⟨fun v hv => ?_, fun v hv v' hv' h => ?_, fun v hv => mob_mem o hv⟩
  · have h2 : v + ((o⁻¹ : ℝ) : ℂ) ≠ 0 := fun h => by
      have h3 : 0 < (v + ((o⁻¹ : ℝ) : ℂ)).im := add_mem _ hv
      rw [h] at h3; simp at h3
    unfold mob
    fun_prop (disch := exact h2)
  · unfold mob at h
    exact add_right_cancel (inv_injective (neg_injective (add_left_cancel h)))

theorem mob_surj {o : ℝ} {y : ℂ} (hy : y ∈ H) : ∃ v ∈ H, mob o v = y := by
  refine ⟨-(y + ((-o : ℝ) : ℂ))⁻¹ + ((-o⁻¹ : ℝ) : ℂ), add_mem _ (N7_1F.J_mem (add_mem _ hy)), ?_⟩
  unfold mob
  have : -(y + ((-o : ℝ) : ℂ))⁻¹ + ((-o⁻¹ : ℝ) : ℂ) + ((o⁻¹ : ℝ) : ℂ) = -(y + ((-o : ℝ) : ℂ))⁻¹ := by push_cast; ring
  rw [this, inv_neg, neg_neg, inv_inv]
  push_cast; ring

/-! ### The chart of one arc -/

/-- The slit chart after the Moebius part. -/
def cmp (l : ArmSlit) (v : ℂ) : ℂ := localCoord l.f (localCoord l.invM v)

/-- The summand of the pull-back. -/
def add (l : ArmSlit) (k : ℝ) (v : ℂ) : ℝ :=
  π / 2 * chi k - chi k * l.arg (localCoord l.invM v) + 2 * chi k * ((l.q : ℂ) - v).arg

variable {a : ArmInput} {l : ArmSlit}

theorem coord_pln (h : Arc a) (hl : l.valid a) : ∃ Φ τ, Pln a Φ τ l.opening l.seed l.other ∧
    ∀ z ∈ Hbar, localCoord l.f z = Φ z := by
  obtain ⟨Φ, τ, P, h1⟩ := pln_of_valid h hl
  exact ⟨Φ, τ, P, fun z hz => by show value (l.f (pt z)) = _; rw [h1 z hz]; rfl⟩

theorem H_sub_Hbar {z : ℂ} (hz : z ∈ H) : z ∈ Hbar := le_of_lt (show 0 < z.im from hz)

theorem conf_f (h : Arc a) (hl : l.valid a) : Conf (localCoord l.f) ∧ localCoord l.f '' H = H \ a.first.finiteTrace := by
  obtain ⟨Φ, τ, P, h1⟩ := coord_pln h hl
  have h2 : EqOn (localCoord l.f) Φ H := fun z hz => h1 z (H_sub_Hbar hz)
  refine ⟨⟨P.conf.1.congr h2, P.conf.2.injOn.congr h2.symm, fun z hz => ?_⟩, ?_⟩
  · rw [h2 hz]; exact (P.conf.2.mapsTo hz).1
  · rw [h2.image_eq]; exact P.conf.2.image_eq

theorem conf_invM (l : ArmSlit) : Conf (localCoord l.invM) := by
  have h2 : EqOn (localCoord l.invM) (mob l.opening) H := fun z hz => invM_coord l hz
  have hc := conf_mob l.opening
  exact ⟨hc.hol.congr h2, hc.inj.congr h2.symm, fun z hz => by rw [h2 hz]; exact hc.maps hz⟩

theorem image_invM (l : ArmSlit) : localCoord l.invM '' H = H := by
  refine subset_antisymm (image_subset_iff.2 (conf_invM l).maps) fun y hy => ?_
  obtain ⟨v, hv, h⟩ := mob_surj (o := l.opening) hy
  exact ⟨v, hv, by rw [invM_coord l hv, h]⟩

theorem conf_cmp (h : Arc a) (hl : l.valid a) : Conf (cmp l) ∧ cmp l '' H = H \ a.first.finiteTrace := by
  have h1 := conf_f h hl
  have h2 := conf_invM l
  refine ⟨⟨h1.1.hol.comp h2.hol h2.maps, h1.1.inj.comp h2.inj h2.maps, h1.1.maps.comp h2.maps⟩, ?_⟩
  rw [← h1.2]
  exact (image_comp (localCoord l.f) (localCoord l.invM) H).trans (by rw [image_invM l])

theorem q_arg_cont (l : ArmSlit) : ContinuousOn (fun v : ℂ => ((l.q : ℂ) - v).arg) H := fun v hv => by
  refine ((Complex.continuousAt_arg ?_).comp (by fun_prop : ContinuousAt (fun v : ℂ => (l.q : ℂ) - v) v)).continuousWithinAt
  refine Or.inr ?_
  have : ((l.q : ℂ) - v).im = -v.im := by simp
  rw [this]; exact neg_ne_zero.2 (ne_of_gt (show 0 < v.im from hv))

theorem arg_cont (hl : l.valid a) : ContinuousOn (fun v => l.arg (localCoord l.invM v)) H :=
  hl.2.2.2.1.1.comp (conf_invM l).hol.continuousOn (conf_invM l).maps

theorem add_cont (hl : l.valid a) (k : ℝ) : ContinuousOn (add l k) H :=
  (continuousOn_const.sub (continuousOn_const.mul (arg_cont hl))).add (continuousOn_const.mul (q_arg_cont l))

/-- **The field in the slit chart is one pull-back.** -/
theorem actual_eq (h : Arc a) (hl : l.valid a) : l.actual a = pullAdd hWin (cmp l) (add l a.k) a.h := by
  have h1 := conf_f h hl
  have h2 := conf_invM l
  have h3 := conf_cmp h hl
  have c1 : ContinuousOn (fun z => -chi a.k * l.arg z) H := continuousOn_const.mul hl.2.2.2.1.1
  have c2 : ContinuousOn (fun v => -chi a.k * (-2 * ((l.q : ℂ) - v).arg)) H :=
    continuousOn_const.mul (continuousOn_const.mul (q_arg_cont l))
  have c3 : ContinuousOn (fun v => -chi a.k * l.arg (localCoord l.invM v) + -chi a.k * (-2 * ((l.q : ℂ) - v).arg)) H :=
    (continuousOn_const.mul (arg_cont hl)).add c2
  show pullAdd hWin (localCoord l.invM) (fun v => -chi a.k * (-2 * ((l.q : ℂ) - v).arg))
    (pullAdd hWin (localCoord l.f) (fun z => -chi a.k * l.arg z) (shift a.h (π / 2 * chi a.k))) = _
  rw [h1.1.pullAdd_comp h2 c1 c2]
  refine DFunLike.ext _ _ fun φ => ?_
  have e : (localCoord l.f ∘ localCoord l.invM) = cmp l := rfl
  rw [e, h3.1.pull c3, h3.1.pull (add_cont hl a.k), N25_2Pin.shift_apply]
  have h4 : mass (h3.1.push φ) = ∫ z, (1 : ℝ) * φ z := by
    rw [← h3.1.push_int φ fun _ => 1]; simp only [one_mul]; rfl
  have h5 : ∫ z, add l a.k z * φ z = (∫ z, (π / 2 * chi a.k) * φ z) + ∫ z,
      (-chi a.k * l.arg (localCoord l.invM z) + -chi a.k * (-2 * ((l.q : ℂ) - z).arg)) * φ z := by
    rw [← integral_add ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _)
      (N4_6FieldCompose.integrable_mul_test (U := hWin) c3 φ)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show add l a.k z * φ z = _
    unfold add; ring
  have h6 : ∫ z, (π / 2 * chi a.k) * φ z = π / 2 * chi a.k * ∫ z, (1 : ℝ) * φ z := by
    simp only [one_mul]; exact integral_const_mul _ _
  rw [h5, h4, h6]
  ring

/-! ### The law of one arc -/

theorem cis_add' (x y : ℝ) : cis (x + y) = cis x * cis y := N42_1Fin.cis_add x y

/-- **The law in the slit chart**, for one arc. -/
theorem fiber_law {κ : Measure HField} [IsProbabilityMeasure κ] {m : HField} (hk : 0 < a.k) (h : Arc a) (hl : l.valid a)
    (hs : (l.steps a).valid)
    (h1 : ∀ φ : HTest, ∫ ω : HField, cis (ω φ) ∂κ = charGaussian (m φ) (greenCov (H \ a.first.finiteTrace) φ φ))
    (hm : HarmonicDist m (H \ a.first.finiteTrace))
    (hv : ∀ v ∈ H, pulled l a.k (hvalue m) v = (l.steps a).mean v) :
    κ.map (fun g => pullAdd hWin (cmp l) (add l a.k) g) = (l.word a).field a.k := by
  obtain ⟨hc, hi⟩ := conf_cmp h hl
  have ha := add_cont hl a.k
  refine N42_1Fin.map_eq_field (hc.meas_pull ha) fun φ => ?_
  obtain ⟨g, hg, hr⟩ := hm
  have hopen : IsOpen (H \ a.first.finiteTrace) := by
    rw [← hi]; exact hc.isOpen QuantumZipper.isOpen_H subset_rfl
  have hgv : ∀ v ∈ H, g (cmp l v) = hvalue m (cmp l v) := fun v hv => by
    have : cmp l v ∈ H \ a.first.finiteTrace := by rw [← hi]; exact ⟨v, hv, rfl⟩
    exact (N26_2.hvalue_eq hopen sdiff_subset hg hr this).symm
  have e1 : ∀ ω : HField, cis (pullAdd hWin (cmp l) (add l a.k) ω φ) =
      cis (∫ z, add l a.k z * φ z) * cis (ω (hc.push φ)) := fun ω => by
    rw [hc.pull ha, add_comm, cis_add']
  simp only [e1]
  rw [integral_const_mul, h1, N42_1Fin.charGaussian_eq, N42_1Fin.charGaussian_eq, ← mul_assoc, ← cis_add']
  have hcov : greenCov (H \ a.first.finiteTrace) (hc.push φ) (hc.push φ) = gc H φ φ := by
    rw [← hi]; exact hc.push_cov QuantumZipper.isOpen_H subset_rfl φ φ
  rw [hcov]
  have hgc : ContinuousOn (fun v => g (cmp l v)) H := fun v hv => by
    have h3 : cmp l v ∈ H \ a.first.finiteTrace := by rw [← hi]; exact ⟨v, hv, rfl⟩
    exact ((hg _ h3).1.continuousAt.comp (f := cmp l) (hc.hol.differentiableAt
      (QuantumZipper.isOpen_H.mem_nhds hv)).continuousAt).continuousWithinAt
  have hmean : (∫ z, add l a.k z * φ z) + m (hc.push φ) = ∫ z, (l.word a).mean a.k z * φ z := by
    rw [hr (hc.push φ) (by rw [← hi]; exact hc.push_sub φ), hc.push_int,
      ← integral_add (N4_6FieldCompose.integrable_mul_test (U := hWin) ha φ)
        (N4_6FieldCompose.integrable_mul_test (U := hWin) hgc φ)]
    have h4 : EqOn ((l.word a).mean a.k) (fun v => add l a.k v + g (cmp l v)) H := fun v hv' => by
      rw [show (l.word a).mean a.k v = (l.steps a).mean v from N42_1Fin.mean_word hk hs hv', ← hv v hv']
      show _ = add l a.k v + g (cmp l v)
      rw [hgv v hv']
      unfold pulled add cmp; ring
    rw [N37_3K0.integral_eq_of_eqOn h4]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ = (add l a.k z + g (cmp l z)) * φ z
    ring
  rw [hmean]

end IGBlueprint.Lib.N43_3Fin.Rst
