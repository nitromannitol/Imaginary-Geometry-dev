import IGBlueprint.Lib.N72_2FinFrl
import IGBlueprint.Lib.N60_4FinMod
import IGBlueprint.Lib.N47_2FinRnd

/-!
# Node 72.2, `FreshStep`: homeomorphisms of the sphere

`aff a b` is `z ↦ az+b`. `small` is `z ↦ (z-1)/2`: the closed disc goes to a disc which touches the circle only at `-1`. `round` is the homeomorphism which
is `roundIn i` on the closed half-plane. `band_map`: a band goes over under a homeomorphism which is conformal in the disks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N72_2Fin

open IGBlueprint.Lib.N60_4Fin
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen Emb pre_of_ordered fill_of disk_closed run_mem mem0 mem1 compl_fill mem_cdisc mem_chalf pole_cdisc roundIn_pt roundIn_pole roundIn_zero first_run)

local notation "I" => unitInterval

variable {X Y a b : Curve} {Z : BankPair} {K t : ℝ} {C : Chamber} {x y : Sph} {ψ : ℝ → ℝ} {F : SphereMap}

/-- The homeomorphism `z ↦ az+b` of the sphere. -/
def aff (a b : ℂ) (ha : a ≠ 0) : Sph ≃ₜ Sph := ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)).onePointCongr

theorem aff_pt {a b : ℂ} (ha : a ≠ 0) (z : ℂ) : aff a b ha (pt z) = pt (a*z+b) := rfl
theorem aff_pole {a b : ℂ} (ha : a ≠ 0) : aff a b ha pole = pole := rfl

theorem aff_symm_pt {a b : ℂ} (ha : a ≠ 0) (z : ℂ) : (aff a b ha).symm (pt z) = pt ((z-b)/a) := by
  rw [Homeomorph.symm_apply_eq, aff_pt]
  congr 1; field_simp; ring

theorem emb_of {h : Sph ≃ₜ Sph} (h0 : ∀ C ∈ Z.disks, pole ∉ C.U) {g : ℂ → ℂ}
    (hg : ∀ C ∈ Z.disks, ∀ z, pt z ∈ C.U → DifferentiableAt ℂ g z ∧ ∀ᶠ v in 𝓝 z, h (pt v) = pt (g v)) : Emb h Z Z.disks := by
  refine ⟨h.continuous.continuousOn, h.injective.injOn, h0, fun C hC z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hg C hC z hz
  refine ⟨by rw [h2.self_of_nhds]; exact OnePoint.coe_ne_infty _, h1.congr_of_eventuallyEq ?_⟩
  filter_upwards [h2] with v hv
  show value (h (pt v)) = _
  rw [hv]; rfl

theorem emb_aff {a b : ℂ} (ha : a ≠ 0) (h0 : ∀ C ∈ Z.disks, pole ∉ C.U) : Emb (aff a b ha) Z Z.disks :=
  emb_of (g := fun z => a*z+b) h0 fun _ _ z _ => ⟨by fun_prop, Eventually.of_forall fun v => aff_pt ha v⟩

theorem emb_aff_symm {a b : ℂ} (ha : a ≠ 0) (h0 : ∀ C ∈ Z.disks, pole ∉ C.U) : Emb (aff a b ha).symm Z Z.disks :=
  emb_of (g := fun z => (z-b)/a) h0 fun _ _ z _ => ⟨by fun_prop, Eventually.of_forall fun v => aff_symm_pt ha v⟩

/-! ### Transport -/

theorem map_mapH (h : Sph ≃ₜ Sph) {g : SphereMap} (hg : Continuous g) (X : Curve) : (X.map h).map g = X.map (g ∘ h) :=
  N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) h.continuous.continuousOn (mapsTo_univ _ _) hg.continuousOn

theorem map_id' (X : Curve) : X.map id = X := N62_7Fin.ofFun_run X

theorem map_symm (h : Sph ≃ₜ Sph) (X : Curve) : (X.map h).map h.symm = X := by
  rw [map_mapH h h.symm.continuous, show (h.symm : Sph → Sph) ∘ h = id from funext h.symm_apply_apply, map_id']

theorem symm_map (h : Sph ≃ₜ Sph) (X : Curve) : (X.map h.symm).map h = X := by
  rw [map_mapH h.symm h.continuous, show (h : Sph → Sph) ∘ h.symm = id from funext h.apply_symm_apply, map_id']

theorem seenH (h : Sph ≃ₜ Sph) (X : Curve) : ∃ α, Seen X (X.map h) h α := exists_seen h.continuous.continuousOn h.injective.injOn

theorem traceH (h : Sph ≃ₜ Sph) (X : Curve) : (X.map h).trace = h '' X.trace := (seenH h X).choose_spec.trace

theorem proj_symm (h : Sph ≃ₜ Sph) (Z : BankPair) : (Z.projected h).projected h.symm = Z := funext fun s => map_symm h (Z s)
theorem symm_proj (h : Sph ≃ₜ Sph) (Z : BankPair) : (Z.projected h.symm).projected h = Z := funext fun s => symm_map h (Z s)

theorem image_symm (h : Sph ≃ₜ Sph) (C : Chamber) : (C.image h).image h.symm = C := by
  obtain ⟨U, p, q⟩ := C
  show Chamber.mk (h.symm '' (h '' U)) (h.symm (h p)) (h.symm (h q)) = _
  rw [h.symm_apply_apply, h.symm_apply_apply, ← image_comp, show (h.symm : Sph → Sph) ∘ h = id from funext h.symm_apply_apply, image_id]

theorem symm_image (h : Sph ≃ₜ Sph) (C : Chamber) : (C.image h.symm).image h = C := image_symm h.symm C

theorem fillH (h : Sph ≃ₜ Sph) (hp : h pole = pole) (A : Set Sph) : planarFill (h '' A) = h '' planarFill A := by
  unfold planarFill
  rw [image_compl h A]
  by_cases h0 : pole ∈ Aᶜ
  · have := h.image_connectedComponentIn h0
    rw [hp] at this
    rw [← this, image_compl]
  · rw [connectedComponentIn_eq_empty h0, connectedComponentIn_eq_empty (by rwa [← hp, h.injective.mem_set_image]), compl_empty,
      image_univ, h.surjective.range_eq]

/-- **A band goes over.** -/
theorem band_map (h : Sph ≃ₜ Sph) (hZ : Z.ordered X) (hE : Emb h Z Z.disks) (hsub : h '' Z.closed ⊆ closure disc)
    (h8 : 8 ≤ K → X.trace = Z.closed) :
    (Z.projected h).bandLaw K (X.map h) ∧ (Z.projected h).disks = (fun C => C.image h) '' Z.disks := by
  obtain ⟨h1, h2, h3⟩ := ordered_homeo h hZ hE
  have hp : pole ∉ (Z.projected h).closed := fun hc => pole_cdisc (hsub (h2 ▸ hc))
  exact ⟨⟨h1, (fill_of (pre_of_ordered h1) (closed_facts h1).1 (closed_facts h1).2 hp).symm, h2 ▸ hsub, fun hK => by
    rw [traceH, h2, h8 hK]⟩, h3⟩

theorem disks_off (hZ : Z.closed ⊆ closure disc) (hC : C ∈ Z.disks) : pole ∉ C.U := fun h =>
  pole_cdisc (hZ (disk_closed hC (subset_closure h)))

theorem disk_op (hC : C ∈ Z.disks) : IsOpen C.U := by obtain ⟨m, hm, -⟩ := hC.2.2.2; exact hm.1.1.1.2.1.1

theorem disks_disc (hZ : Z.closed ⊆ closure disc) (hC : C ∈ Z.disks) : C.U ⊆ disc :=
  open_disc (disk_op hC) ((subset_closure.trans (disk_closed hC)).trans hZ)

theorem piece_mapH (h : Sph ≃ₜ Sph) (hp : X.precedes C.enter C.leave) : (C.image h).piece (X.map h) = (C.piece X).map h :=
  (seenH h X).choose_spec.between hp

/-- The last part of a curve goes over. -/
theorem rides_map (h : Rides a b ψ) (hb : b.Simple) (hF : ContinuousOn F b.trace) (hi : InjOn F b.trace) :
    ∃ φ, Rides (a.map F) (b.map F) φ := by
  obtain ⟨α, hα⟩ := exists_seen (hF.mono h.sub) (hi.mono h.sub)
  obtain ⟨β, hβ⟩ := exists_seen hF hi
  have ha := h.simple hb
  refine Rides.mk' (hα.simple.2 ha) (hβ.simple.2 hb) ?_ (fun u hu v hv huv => ?_) ?_
  · rw [hα.trace, hβ.trace]; exact image_mono h.sub
  · obtain ⟨p, hp, rfl⟩ := hα.surj hu
    obtain ⟨q, hq, rfl⟩ := hα.surj hv
    rw [hα.run p hp, hα.run q hq, hβ.precedes (h.sub (run_mem a hp)) (h.sub (run_mem a hq)), ← h.prec hb (run_mem a hp) (run_mem a hq)]
    exact prec_run ha hp hq ((hα.mono.le_iff_le hp hq).1 huv)
  · rw [hα.finish, hβ.finish, h.finish]

theorem TailAt.map (h : TailAt a b x) (ha : a.Simple) (hb : b.Simple) (h1 : ContinuousOn F a.trace) (h2 : InjOn F a.trace)
    (h3 : ContinuousOn F b.trace) (h4 : InjOn F b.trace) : TailAt (a.map F) (b.map F) (F x) := by
  obtain ⟨T, ψ, φ, k1, k2, k3⟩ := h
  obtain ⟨ψ', l1⟩ := rides_map k1 ha h1 h2
  obtain ⟨φ', l2⟩ := rides_map k2 hb h3 h4
  obtain ⟨α, hα⟩ := exists_seen (h1.mono k1.sub) (h2.mono k1.sub)
  exact ⟨_, ψ', φ', l1, l2, by rw [hα.start, k3]⟩

/-! ### The two maps -/

/-- `z ↦ (z-1)/2`. -/
def small : Sph ≃ₜ Sph := aff (1/2) (-1/2) (by norm_num)

theorem small_pole : small pole = pole := rfl
theorem small_pt (z : ℂ) : small (pt z) = pt ((z-1)/2) := by
  refine (aff_pt _ z).trans ?_
  congr 1; ring

theorem mem_disc {z : ℂ} : pt z ∈ disc ↔ ‖z‖ < 1 := by
  constructor
  · rintro ⟨w, hw, e⟩; rw [← OnePoint.coe_injective e]; exact mem_ball_zero_iff.1 hw
  · exact fun h => ⟨z, mem_ball_zero_iff.2 h, rfl⟩

theorem small_start : small (pt (-1)) = pt (-1) := by rw [small_pt]; congr 1; norm_num

theorem small_disc {x : Sph} (hx : x ∈ closure disc) : small x ∈ insert (pt (-1)) disc := by
  induction x using OnePoint.rec with
  | infty => exact absurd hx pole_cdisc
  | coe z =>
    have h1 : ‖z‖ ≤ 1 := mem_cdisc.1 hx
    by_cases hz : z = -1
    · subst hz; exact Or.inl small_start
    · refine Or.inr ?_
      rw [show ((z : ℂ) : Sph) = pt z from rfl, small_pt, mem_disc, norm_div, Complex.norm_ofNat, div_lt_one two_pos]
      have h2 : Complex.normSq z ≤ 1 := by rw [Complex.normSq_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg _) h1
      rw [← abs_norm, ← abs_two, ← sq_lt_sq, ← Complex.normSq_eq_norm_sq]
      rw [Complex.normSq_apply] at h2 ⊢
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      by_contra h
      have h3 : z.re = -1 := by nlinarith
      refine hz (Complex.ext (by simpa using h3) ?_)
      have : z.im * z.im ≤ 0 := by nlinarith
      simpa using (mul_self_eq_zero.1 (le_antisymm this (mul_self_nonneg _)))

theorem small_cdisc {x : Sph} (hx : x ∈ closure disc) : small x ∈ closure disc := by
  rcases small_disc hx with h | h
  · rw [h, mem_cdisc]; simp
  · exact subset_closure h

theorem start_disc : pt (-1) ∉ disc := by rw [mem_disc]; simp

/-- The homeomorphism which is `roundIn i` on the closed half-plane. -/
def round : Sph ≃ₜ Sph := model.trans (aff 2 (-1) (by norm_num))

theorem round_pt {z : ℂ} (h : z + Complex.I ≠ 0) : round (pt z) = pt ((z-Complex.I)/(z+Complex.I)) := by
  show aff 2 (-1) _ (toModel (pt z)) = _
  rw [toModel_pt h, aff_pt]
  congr 1; field_simp; ring

theorem I_mem : Complex.I ∈ H := by show 0 < Complex.I.im; simp

theorem round_eq : EqOn round (roundIn Complex.I) (closure half) := by
  intro x hx
  induction x using OnePoint.rec with
  | infty =>
    show aff 2 (-1) _ (toModel pole) = _
    rw [toModel_pole, aff_pt]
    refine Eq.trans ?_ (roundIn_pole I_mem).symm
    congr 1; norm_num
  | coe z =>
    have hz : 0 ≤ z.im := mem_chalf.1 hx
    refine (round_pt (add_I_ne hz)).trans ((roundIn_pt I_mem hz).trans ?_).symm
    congr 1
    unfold N33_1Fin.hd
    simp

theorem round_zero : round (pt 0) = pt (-1) := by
  rw [round_pt (by simp)]
  congr 1; simp [Complex.I_ne_zero]

theorem round_symm_pt {w : ℂ} (h : 1 - w ≠ 0) : round.symm (pt w) = pt (Complex.I*(1+w)/(1-w)) := by
  rw [Homeomorph.symm_apply_eq]
  have h1 : Complex.I*(1+w)/(1-w) + Complex.I = 2*Complex.I/(1-w) := by field_simp; ring
  rw [round_pt (by rw [h1]; exact div_ne_zero (by simp) h), h1]
  congr 1
  field_simp
  ring

theorem emb_round (h : ∀ C ∈ Z.disks, C.U ⊆ half) : Emb round Z Z.disks := by
  have him : ∀ C ∈ Z.disks, ∀ z, pt z ∈ C.U → 0 < z.im := fun C hC z hz => half_im (h C hC hz)
  refine emb_of (g := fun z => (z-Complex.I)/(z+Complex.I)) (fun C hC h0 => ?_) fun C hC z hz => ⟨?_, ?_⟩
  · obtain ⟨z, -, e⟩ := h C hC h0; exact OnePoint.coe_ne_infty z e
  · exact (differentiableAt_id.sub_const _).div (differentiableAt_id.add_const _) (add_I_ne (him C hC z hz).le)
  · filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds (him C hC z hz)] with v hv using round_pt (add_I_ne (le_of_lt hv))

theorem emb_round_symm (h : ∀ C ∈ Z.disks, C.U ⊆ disc) : Emb round.symm Z Z.disks := by
  have hne : ∀ C ∈ Z.disks, ∀ z, pt z ∈ C.U → 1 - z ≠ 0 := fun C hC z hz h0 => by
    have := h C hC hz
    rw [show z = 1 by linear_combination -h0] at this
    exact one_disc this
  refine emb_of (g := fun w => Complex.I*(1+w)/(1-w)) (fun C hC h0 => ?_) fun C hC z hz => ⟨?_, ?_⟩
  · obtain ⟨z, -, e⟩ := h C hC h0; exact OnePoint.coe_ne_infty z e
  · exact ((differentiableAt_id.const_add _).const_mul _).div (differentiableAt_id.const_sub _) (hne C hC z hz)
  · filter_upwards [(isOpen_ne_fun (f := fun v : ℂ => 1 - v) (by fun_prop) continuous_const).mem_nhds (hne C hC z hz)] with v hv
      using round_symm_pt hv

end IGBlueprint.Lib.N72_2Fin
