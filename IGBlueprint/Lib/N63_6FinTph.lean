import IGBlueprint.Lib.N63_6FinTpg
import IGBlueprint.Lib.N63_6FinCut
import IGBlueprint.Lib.N63_6FinStm

/-!
# Node 63.6: common charts of two landed stems

`gw ω G`: the chart of the window seen from its side `ω`; `tw ω s`: the side of the slit which lies there. `exists_duo`: two landed stems
inside the observed region with the same preimage give a `Duo`, for each side of the window. `win_field`: the fields agree in the window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (Hc hf ext)
open IGBlueprint.Lib.N62_7Fin (Slit)

/-- The side `s` of the half-plane at the side `ω` of the window. -/
def tw (ω s : Side) : Side := ω.select s.opp s

/-- The chart of the window seen from the side `ω`. -/
def gw (ω : Side) (G : ℂ → ℂ) (u : ℂ) : ℂ := sg ω (G (sg ω u))

theorem tw_sg (ω s : Side) (v : ℂ) : sg (tw ω s) v = sg s (sg ω v) := by cases ω <;> cases s <;> simp [tw, sg, Side.select, Side.opp]

theorem tw_flp (ω s : Side) (h : HField) : flp (tw ω s) h = flp ω (flp s h) := by
  cases ω <;> cases s
  · exact (flp_flp h).symm
  · rfl
  · rfl
  · rfl

theorem tw_sign (ω s : Side) : (tw ω s).sign = ω.sign * s.sign := by cases ω <;> cases s <;> simp [tw, Side.sign, Side.select, Side.opp]

theorem sg_ball (ω : Side) {r : ℝ} {u : ℂ} : sg ω u ∈ ball (0:ℂ) r ↔ u ∈ ball (0:ℂ) r := by
  have h : ‖sg ω u‖ = ‖u‖ := by have := sg_norm ω u 0; simpa [show sg ω 0 = 0 by cases ω <;> simp [sg]] using this
  rw [mem_ball_zero_iff, mem_ball_zero_iff, h]

theorem sg_half (ω : Side) {r : ℝ} {u : ℂ} : sg ω u ∈ halfDisk r ↔ u ∈ halfDisk r := by
  show (0 < (sg ω u).im ∧ sg ω u ∈ ball (0:ℂ) r) ↔ (0 < u.im ∧ u ∈ ball (0:ℂ) r)
  rw [sg_ball, sg_im]

theorem sg_hd (ω : Side) {r : ℝ} {u : ℂ} : sg ω u ∈ hd r ↔ u ∈ hd r := by
  have h : ‖sg ω u‖ = ‖u‖ := by have := sg_norm ω u 0; simpa [show sg ω 0 = 0 by cases ω <;> simp [sg]] using this
  show (0 ≤ (sg ω u).im ∧ ‖sg ω u‖ ≤ r) ↔ (0 ≤ u.im ∧ ‖u‖ ≤ r)
  rw [h, sg_im]

theorem img_gw (ω : Side) (G : ℂ → ℂ) (r : ℝ) : gw ω G '' hd r = sg ω '' (G '' hd r) := by
  ext y; constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨_, (sg_hd ω).2 hu, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨sg ω u, (sg_hd ω).2 hu, by unfold gw; rw [sg_sg]⟩

section Window

variable {E : SharedEnd} {G : ℂ → ℂ} (w : Win E G)
include w

theorem gc_gw (ω : Side) : Gc (gw ω G) where
  hol := (sg_diff ω isOpen_ball w.hol).mono fun _ hz => (sg_ball ω).2 hz
  inj := fun _ hu _ hv e => sg_inj ω (w.inj ((sg_ball ω).2 hu) ((sg_ball ω).2 hv) (sg_inj ω e))
  up := fun z hz h => by unfold gw; rw [sg_im]; exact w.up _ ((sg_ball ω).2 hz) (by rwa [sg_im])
  re := fun z hz h => by unfold gw; rw [sg_im]; exact w.re _ ((sg_ball ω).2 hz) (by rwa [sg_im])
  dn := fun z hz h => by unfold gw; rw [sg_im]; exact w.dn ((sg_ball ω).2 hz) (by rwa [sg_im])

theorem place_pt {u : ℂ} (hu : u ∈ ball (0:ℂ) 2) (h0 : 0 ≤ u.im) : E.place (pt u) = pt (sg E.ori (G u)) := by
  show E.ori.toRight (E.f (pt u)) = _
  rw [w.eq u hu h0, toRight_pt]

theorem place_tw (ω : Side) {u : ℂ} (hu : u ∈ ball (0:ℂ) 2) (h0 : 0 ≤ u.im) :
    E.place (pt (sg ω u)) = pt (sg (tw ω E.ori) (gw ω G u)) := by
  rw [place_pt w ((sg_ball ω).2 hu) (by rwa [sg_im]), tw_sg]; unfold gw; rw [sg_sg]

theorem win_eq : EqOn (localCoord E.f) G (halfDisk 2) := fun u hu => by
  show value (E.f (pt u)) = _
  rw [w.eq u hu.2 (le_of_lt hu.1)]; rfl

theorem win_lift (hE : E.valid) (ω : Side) : Lift (halfDisk 2) (gw ω G) (fun u => ω.sign * E.arg (sg ω u)) := by
  have ho := N26_2.isOpen_halfDisk 2
  refine sg_lift ω ho (fun z hz => (sg_half ω).2 hz) (w.hol.mono inter_subset_right) ⟨hE.2.2.2.2.2.1.1, fun z hz => ?_⟩
  have h1 := hE.2.2.2.2.2.1.2 z hz
  rwa [((win_eq w).eventuallyEq_of_mem (ho.mem_nhds hz)).deriv_eq] at h1

omit w in
theorem win_out (hE : E.valid) (ω : Side) {x : ℝ} (hx : |x| < 2) :
    Tendsto (fun u => ω.sign * E.arg (sg ω u)) (𝓝[halfDisk 2] (x : ℂ)) (𝓝 0) := by
  have hx' : |ω.sign * x| < 2 := by cases ω <;> simpa [Side.sign] using hx
  have h1 := (hE.2.2.2.2.2.2.1 _ (abs_lt.1 hx')).2
  have h2 : Tendsto (sg ω) (𝓝[halfDisk 2] (x : ℂ)) (𝓝[halfDisk 2] ((ω.sign * x : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h4 := (sg_cont ω).tendsto (x:ℂ)
      rw [sg_real] at h4; exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv using (sg_half ω).2 hv
  have h3 := (h1.comp h2).const_mul ω.sign
  rwa [mul_zero] at h3

end Window

variable {E E' : SharedEnd} {O : Region} {a b : Arrival} {G G' : ℂ → ℂ}

/-- **The fields agree in the window, seen from either side.** -/
theorem win_field (hC : Comp E E' O a b) (hk : b.k = a.k) (w : Win E G) (w' : Win E' G') (ω : Side) :
    coordField (hCap 2) (gw ω G) (fun u => ω.sign * E.arg (sg ω u)) (chi a.k) (flp (tw ω E.ori) a.angleField) =
      coordField (hCap 2) (gw ω G') (fun u => ω.sign * E'.arg (sg ω u)) (chi a.k) (flp (tw ω E'.ori) b.angleField) := by
  obtain ⟨hE, hE', hf, -⟩ := hC
  have hcap : points (hCap 2) = halfDisk 2 := cap_points 2
  have e1 : ∀ {E : SharedEnd} {G : ℂ → ℂ} (g : HField) (χ : ℝ), Win E G → coordField (hCap 2) (localCoord E.f) E.arg χ g = coordField (hCap 2) G E.arg χ g :=
    fun g χ w => N14_1.pullAdd_congrOn (by rw [hcap]; exact win_eq w) (fun _ _ => rfl) g
  have h1 : coordField (hCap 2) G E.arg (chi a.k) (flp E.ori a.angleField) = coordField (hCap 2) G' E'.arg (chi a.k) (flp E'.ori b.angleField) := by
    rw [← e1 _ _ w, ← e1 _ _ w']
    have h2 := hf
    unfold fieldOf at h2
    rw [hk] at h2
    exact h2
  rw [tw_flp, tw_flp]
  have hsub : halfDisk 2 ⊆ ball (0:ℂ) 2 := inter_subset_right
  exact flp_eq ω (V := hCap 2) (fun z => by rw [hcap]; exact sg_half .left) (by rw [hcap]; exact w.hol.mono hsub) (by rw [hcap]; exact w.inj.mono hsub)
    (by rw [hcap]; exact fun z hz => w.up z hz.2 hz.1) (by rw [hcap]; exact hE.2.2.2.2.2.1.1) (by rw [hcap]; exact w'.hol.mono hsub)
    (by rw [hcap]; exact w'.inj.mono hsub) (by rw [hcap]; exact fun z hz => w'.up z hz.2 hz.1) (by rw [hcap]; exact hE'.2.2.2.2.2.1.1) h1

/-- A radius for the observed region. -/
theorem exists_rad (hb : closure O ∩ closure half ⊆ pt '' ball (0:ℂ) 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 2 ∧ ∀ v : ℂ, pt v ∈ O → 0 ≤ v.im → v ∈ hd ρ := by
  have hKc : IsCompact (closure O ∩ closure half) := (isClosed_closure.inter isClosed_closure).isCompact
  have h1 : IsCompact (pt ⁻¹' (closure O ∩ closure half)) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff.2 ?_
    have h2 : pt '' (pt ⁻¹' (closure O ∩ closure half)) = closure O ∩ closure half :=
      image_preimage_eq_of_subset fun y hy => by obtain ⟨v, -, rfl⟩ := hb hy; exact ⟨v, rfl⟩
    show IsCompact (pt '' (pt ⁻¹' (closure O ∩ closure half)))
    rw [h2]; exact hKc
  rcases (pt ⁻¹' (closure O ∩ closure half)).eq_empty_or_nonempty with h0 | h0
  · refine ⟨1, one_pos, one_lt_two, fun v hv hv0 => absurd (show v ∈ pt ⁻¹' (closure O ∩ closure half) from ?_) (by rw [h0]; exact notMem_empty v)⟩
    exact ⟨subset_closure hv, N1_1.pt_mem_cl hv0⟩
  · obtain ⟨m, hm, hmm⟩ := h1.exists_isMaxOn h0 continuous_norm.continuousOn
    obtain ⟨m', hm', e⟩ := hb hm
    refine ⟨max ‖m‖ 1, by positivity, max_lt ?_ one_lt_two, fun v hv hv0 => ⟨hv0, le_max_of_le_left (hmm ⟨subset_closure hv, N1_1.pt_mem_cl hv0⟩)⟩⟩
    rw [← OnePoint.coe_injective e]; exact mem_ball_zero_iff.1 hm'

/-- The preimage in the window of a curve inside the observed region. -/
theorem trace_gw (w : Win E G) (r : Rm E O) (hb : closure O ∩ closure half ⊆ pt '' ball (0:ℂ) 2) {A : Curve} (hA : A.trace ⊆ E.room O) (ω : Side) :
    sg (tw ω E.ori) '' A.finiteTrace = gw ω G '' {u | u ∈ ball (0:ℂ) 2 ∧ 0 ≤ u.im ∧ pt (sg ω u) ∈ (E.stop O A).trace} := by
  have hcts : ContinuousOn E.inv A.trace := r.inv_cont.mono (hA.trans Rm.sub_img)
  have htr : (E.stop O A).trace = E.inv '' A.trace := by
    rw [r.stop_in hA]; exact (N7_4Fin.map_facts' hcts).2.2
  ext y; constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, ⟨hxO, hx⟩, e⟩ := hA (show pt q ∈ A.trace from hq)
    have hi : x ∈ (E.stop O A).trace := by rw [htr]; exact ⟨pt q, hq, by rw [← e, r.inv_place hx]⟩
    obtain ⟨m, hm, rfl⟩ := hb ⟨subset_closure hxO, base_sub hx⟩
    have h0 : 0 ≤ m.im := by
      obtain ⟨u, hu, e1⟩ := hx
      rw [← OnePoint.coe_injective e1]; exact (N27_6Fin.clHalf_sub hu).1
    have h1 := place_tw w ω ((sg_ball ω).2 hm) (by rwa [sg_im])
    rw [sg_sg, e] at h1
    refine ⟨sg ω m, ⟨(sg_ball ω).2 hm, by rwa [sg_im], by rwa [sg_sg]⟩, ?_⟩
    rw [OnePoint.coe_injective h1, sg_sg]
  · rintro ⟨u, ⟨hu, h0, hi⟩, rfl⟩
    rw [htr] at hi
    obtain ⟨q, hq, e⟩ := hi
    obtain ⟨x, ⟨hxO, hx⟩, rfl⟩ := hA hq
    rw [r.inv_place hx] at e
    rw [e, place_tw w ω hu h0] at hq
    exact ⟨_, hq, sg_sg _ _⟩

/-- **Common charts of two landed stems, at each side of the window.** -/
theorem exists_chs (hC : Comp E E' O a b) (S : Slit a.stem a.z a.x a.port a.seam) (S' : Slit b.stem b.z b.x b.port b.seam) (w : Win E G)
    (w' : Win E' G') (hA : a.stem.trace ⊆ E.room O) (hA' : b.stem.trace ⊆ E'.room O) (he : E.stop O a.stem = E'.stop O b.stem) (ω : Side) :
    ∃ (φ h t : ℂ → ℂ) (ρ : ℝ), ρ < 2 ∧ (∀ v : ℂ, pt v ∈ O → 0 ≤ v.im → v ∈ hd ρ) ∧
      Chs (gw ω G) (gw ω G') (fs a.stem (tw ω E.ori) (a.port (tw ω E.ori))) (fs b.stem (tw ω E'.ori) (b.port (tw ω E'.ori)))
        (sg (tw ω E.ori) '' ext a.stem) (sg (tw ω E'.ori) '' ext b.stem) a.width b.width ρ φ h t := by
  obtain ⟨r, r'⟩ := Comp_rm hC
  obtain ⟨ρ, h0, h2, hρ⟩ := exists_rad hC.2.2.2.2.1
  have D : Duo (gw ω G) (gw ω G') (fs a.stem (tw ω E.ori) (a.port (tw ω E.ori))) (fs b.stem (tw ω E'.ori) (b.port (tw ω E'.ori)))
      (sg (tw ω E.ori) '' ext a.stem) (sg (tw ω E'.ori) '' ext b.stem) (sg (tw ω E.ori) '' a.stem.finiteTrace)
      (sg (tw ω E'.ori) '' b.stem.finiteTrace) {u | u ∈ ball (0:ℂ) 2 ∧ 0 ≤ u.im ∧ pt (sg ω u) ∈ (E.stop O a.stem).trace}
      ((tw ω E.ori).sign * a.x) ((tw ω E'.ori).sign * b.x) a.width b.width ρ ((ρ + 2) / 2) := by
    refine ⟨gc_gw w ω, gc_gw w' ω, slc_of S _, slc_of S' _, h0, by linarith, by linarith, fun u hu => ?_,
      trace_gw w r hC.2.2.2.2.1 hA ω, by rw [he]; exact trace_gw w' r' hC.2.2.2.2.1 hA' ω⟩
    refine (sg_hd ω).1 (hρ _ ?_ (by rw [sg_im]; exact hu.2.1))
    have h3 := hu.2.2
    rw [r.stop_in hA, (N7_4Fin.map_facts' (r.inv_cont.mono (hA.trans Rm.sub_img))).2.2] at h3
    obtain ⟨y, hy, e⟩ := h3
    obtain ⟨x, ⟨hxO, hx⟩, rfl⟩ := hA hy
    rw [r.inv_place hx] at e
    rw [← e]; exact hxO
  obtain ⟨φ, h, t, C⟩ := D.charts
  exact ⟨φ, h, t, ρ, h2, hρ, C⟩

end IGBlueprint.Lib.N63_6Fin
