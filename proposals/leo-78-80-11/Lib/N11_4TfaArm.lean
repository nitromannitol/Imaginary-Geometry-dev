import IGBlueprint.Lib.N11_4TfaEps
import IGBlueprint.Lib.N11_4TfaWrd

/-! # Node 11.4, the third gate: the arcs and the box of the middle

`arc_path`: from a point of an arc up to the level `15L` one gets along the arc, on the middle arcs of the label, beyond the level `20L`.
`box_hid`, `box_arcQ`: the box of the middle misses what lies behind the cuts and, if there is an arc, the central arcs of the flanks. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn

local notation "I" => unitInterval

variable {J : Junction}

theorem shift_dn (J : Junction) (D : ℝ) (p : Sph) : N11_4Rdg.shiftH J (dn J D p) = zm J.e (D + (J.box .redraw).off) p := by
  have h := N11_4Rfl.dil_shift J 0 (dn J D p)
  rw [N11_4Rfl.dil_zero] at h
  rw [h]
  induction p using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show pt ((Real.exp (J.e.sign * (0 + N11_4Rfl.lag J)) : ℂ) * ((Real.exp (-(J.e.sign * J.deep D)) : ℂ) * w)) =
      pt ((Real.exp (-(J.e.sign * (D + (J.a : ℝ) * J.L))) : ℂ) * w)
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 5
    unfold N11_4Rfl.lag Junction.deep; ring

theorem zm_near (e : End) (h d : ℝ) (p : Sph) : zm e h p ∈ e.near d ↔ p ∈ e.near (d + h) := N11_4F.near_dil _ _ _ _

theorem off_le (hJ : J.OK) (D : ℝ) : D + (J.box .redraw).off ≤ J.deep D := by
  have h1 : (J.a : ℝ) ≤ ((max J.a J.b : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  have := mul_le_mul_of_nonneg_right h1 hJ.pos.le
  show D + (J.a : ℝ) * J.L ≤ D + _
  linarith

variable {J₀ J₁ : Junction} {x : MidChord}

/-- **The way out along an arc.** -/
theorem arc_path (hJ : J₁.OK) {m : Curve} (hm : x.Arc J₀ J₁ .redraw m) : (J₁.midK J₁.i).Nonempty ∧
    ∀ p ∈ m.trace, dn J₁ x.D₁ p ∈ lev J₁ 15 → ∃ γ : ℝ → Sph, ContinuousOn γ I ∧ γ 0 = dn J₁ x.D₁ p ∧ γ 1 ∉ lev J₁ 20 ∧ ∀ u ∈ I, γ u ∈ midM J₁ := by
  have hL := hJ.pos
  have hle := off_le hJ x.D₁
  set h₁ := x.D₁ + (J₁.box .redraw).off with hh
  set G : ℝ → Sph := fun u => zm J₁.e h₁ (m.run u) with hG
  have hGc : ContinuousOn G I := (N17_2Rev.continuous_dilation (Real.exp_pos _)).comp_continuousOn (N11_3Fin.run_cont m)
  have e0 : zoomEnd J₁.e h₁ m = seg G 0 1 := by
    conv_lhs => rw [seg_run m]
    exact N11_4Rdn.zoom_seg J₁.e h₁ (N11_3Fin.run_cont m) I0 I1
  have h1 : startIn (J₁.midK J₁.i) J₁.e (20 * J₁.L) (15 * J₁.L) (zoomEnd J₁.e h₁ m).rev := hm.central₁
  rw [e0, seg_rev hGc I0 I1] at h1
  obtain ⟨r, hr, k1, k2, k3⟩ := (N11_4Arr.seg_startIn hGc I1 I0 _ J₁.e _ _).1 h1
  refine ⟨⟨_, k1⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ hp
  have ev : ∀ v : ℝ, 1 + (0 - 1) * v = 1 - v := fun v => by ring
  rw [ev] at k1 k2
  have hr' : 1 - r ∈ I := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hur : 1 - r ≤ u := by
    by_contra k
    have k4 := k3 (1 - u) ⟨by linarith, by linarith [hu.1]⟩
    rw [ev, sub_sub_cancel] at k4
    refine k4 ((zm_near _ _ _ _).2 (near_mono ?_ ((dn_near _ _ _ _).1 hp)))
    linarith
  have tr : ∀ v ∈ Icc (1 - r) 1, dn J₁ x.D₁ (m.run v) ∈ midM J₁ := fun v hv => by
    refine ⟨_, k1, ?_⟩
    rw [shift_dn, seg_trace hGc I1 hr', uIcc_of_ge hr'.2]
    exact ⟨v, hv, rfl⟩
  have hseg : ∀ y ∈ I, u + (1 - r - u) * y ∈ Icc (1 - r) 1 := fun y hy => by
    constructor <;> nlinarith [hy.1, hy.2, hu.2]
  refine ⟨fun y => dn J₁ x.D₁ (m.run (u + (1 - r - u) * y)), ?_, ?_, ?_, fun y hy => tr _ (hseg y hy)⟩
  · refine (N17_2Rev.continuous_dilation (Real.exp_pos _)).comp_continuousOn ((N11_3Fin.run_cont m).comp (by fun_prop) fun y hy => ?_)
    exact ⟨hr'.1.trans (hseg y hy).1, (hseg y hy).2⟩
  · show dn _ _ (m.run (u + (1 - r - u) * 0)) = _
    rw [mul_zero, add_zero]
  · show dn _ _ (m.run (u + (1 - r - u) * 1)) ∉ _
    rw [mul_one, add_sub_cancel]
    intro k
    refine k2 ((zm_near _ _ _ _).2 (near_mono ?_ ((dn_near _ _ _ _).1 k)))
    linarith

/-! ### The box of the middle -/

/-- The box of the middle in the coordinates of the shields. -/
theorem box_dn {p : Sph} (hp : p ∈ midArea J₁ .redraw x) : N11_4Rdg.shiftH J₁ (dn J₁ x.D₁ p) ∈ (J₁.mid J₁.i).box.area := by
  obtain ⟨b, hb, rfl⟩ := hp
  rw [shift_dn]
  exact (zm_dil J₁.e _ b).symm ▸ hb

theorem box_half (hJ : J.OK) {p : Sph} (hp : N11_4Rdg.shiftH J p ∈ (J.mid J.i).box.area) : p ∈ half := by
  rw [(hJ.models.midBox J.i).box] at hp
  exact (N11_4Rfl.shift_half J p).1 ((hJ.valid.1 J.i).1.2.2 hp)

theorem box_hid (hJ : J.OK) (t : Side) {p : Sph} (hp : N11_4Rdg.shiftH J p ∈ (J.mid J.i).box.area) : p ∉ hid J t := fun h => by
  have hh := box_half hJ hp
  rw [(hJ.models.midBox J.i).box] at hp
  unfold hid at h
  split_ifs at h with hw
  · exact half_no_ray hh h.1
  · have ap := (hJ.models.apart J.i J.h J.j J.a J.b hJ.fits t hw).1
    have e : dilation (Real.exp (J.e.sign * ((J.a : ℝ) * J.L))) (N11_4Rdg.shiftH J p) = dilation (Real.exp (J.e.sign * (((max J.a J.b : ℕ) : ℝ) * J.L))) p := by
      rw [N11_4Rfl.dil_shift, show (J.a : ℝ) * J.L + N11_4Rfl.lag J = ((max J.a J.b : ℕ) : ℝ) * J.L by unfold N11_4Rfl.lag; ring]
    have h1 : dilation (Real.exp (J.e.sign * (((max J.a J.b : ℕ) : ℝ) * J.L))) p ∈ boxAt J.e ((J.a : ℝ) * J.L) (J.A.mid J.i).B := e ▸ mem_image_of_mem _ hp
    rcases h with ⟨z, hz, rfl⟩ | h
    · exact disjoint_left.1 ap.boxes h1 (mem_image_of_mem _ ⟨z, hz.1, rfl⟩)
    · refine disjoint_left.1 ap.right h1 ?_
      refine closure_mono ?_ (image_closure_subset_closure_image (N17_2Rev.continuous_dilation (Real.exp_pos _)) (mem_image_of_mem _ h))
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨r, hr, hq⟩ := mem_iUnion₂.1 hq
      obtain ⟨i, hi, k⟩ := N11_4Rfl.follows_mem hr.2.2.2.1 hq
      exact mem_iUnion₂.2 ⟨i, hi, mem_image_of_mem _ k⟩

theorem box_arcQ (hJ : J.OK) (hM : (J.midK J.i).Nonempty) (t : Side) {p : Sph} (hp : N11_4Rdg.shiftH J p ∈ (J.mid J.i).box.area) : p ∉ arcQ J t := fun h => by
  have hh := box_half hJ hp
  rw [(hJ.models.midBox J.i).box] at hp
  unfold arcQ at h
  split_ifs at h with hw
  · exact half_no_ray hh h.1
  · obtain ⟨-, ⟨y, hy, h2⟩, -⟩ := h
    obtain ⟨z, hz⟩ := hM
    exact disjoint_left.1 (hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits t hw z hz y hy).2.2.2.2.2 h2 ⟨_, hp, N11_4Rfl.back_shift J p⟩

end IGBlueprint.Lib.N11_4Tfa
