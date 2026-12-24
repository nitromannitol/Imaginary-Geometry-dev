import IGBlueprint.Lib.N11_4TgmFlk

/-! # Node 11.4, `TrimLaneStep`: the rest of the fixed flank and its ray

`tail_eq`: what is kept of the fixed flank is a piece `[w, s]` of its path, `0 < w`, within the level `5L`. `ray` the ray to the end point; it stays in the windows of its
first point and meets the end point only at the end. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa

local notation "I" => unitInterval

variable {J : Junction} {t : Side} {D : ℝ} {c : Curve}

/-- The flank from the end of `J`. -/
def frm (J : Junction) (c : Curve) (u : ℝ) : Sph := c.run (N11_4Tfa.dir J u)

theorem frm_cont (J : Junction) (c : Curve) : ContinuousOn (frm J c) I :=
  (N11_3Fin.run_cont c).comp (by unfold N11_4Tfa.dir; split_ifs <;> fun_prop) fun _ hu => dir_mem J hu

theorem frm_inj (J : Junction) (sc : c.Simple) : InjOn (frm J c) I := fun u hu v hv e => by
  have := sc (dir_mem J hu) (dir_mem J hv) e
  rw [← dir_dir (J := J) u, this, dir_dir]

theorem dn_end (J : Junction) (D : ℝ) : dn J D (J.e.turn (pt 0)) = J.e.turn (pt 0) := dilation_turn_zero _ _

theorem dn_inj (J : Junction) (D : ℝ) : Function.Injective (dn J D) := fun p q h => by rw [← up_dn J D p, h, up_dn]

theorem frm_zero (hc : halfChord c) : frm J c 0 = J.e.turn (pt 0) := dn_inj J 0 ((path_ends (J := J) (D := 0) hc).1.trans (dn_end J 0).symm)

/-- **The part behind the cut**, as a curve. -/
theorem cutTo_eq {Z : Region} (hZ : IsClosed Z) {s : ℝ} (hs : s ∈ I) (vs : frm J c s ∈ Z) (os : ∀ u ∈ I, s < u → frm J c u ∉ Z) :
    c.cutTo J.e Z = seg (frm J c) 0 s := by
  have hX := frm_cont J c
  have e1 : J.e.outward c = seg (frm J c) 0 1 := by
    unfold frm N11_4Tfa.dir
    generalize J.e = e
    cases e
    · exact seg_run c
    · show c.part 1 0 = _
      refine N5_2.ofFun_congr fun x _ => ?_
      show c.run (1 + (0 - 1) * x) = c.run (1 - (0 + (1 - 0) * x))
      congr 1; ring
  unfold Curve.cutTo
  show ((J.e.outward c).rev.after ((J.e.outward c).rev.through Z)).rev = _
  rw [e1, seg_rev hX I0 I1, hit_down hX I0 I1 hs hZ (fun t ht h _ => os t ht h) vs, rest_down hX I0 I1 hs, seg_rev hX hs I0]

theorem level_dn (hL : 0 < J.L) {d : ℝ} {p : Sph} : p ∈ extendedLevel J.e (J.deep D + d) ↔ dn J D p ∈ extendedLevel J.e d := by
  rw [level_near hL, level_near hL, dn_near, add_comm d]
  refine and_congr_right fun _ => ⟨fun h r hr => (dn_near _ _ _ _).2 (h _ (by linarith)), fun h r hr => ?_⟩
  have := (dn_near _ _ _ _).1 (h (r - J.deep D) (by linarith))
  rwa [sub_add_cancel] at this

/-- The gate of a shield lies off the level `10L` towards the end. -/
theorem gate_off (hJ : J.OK) (h : J.e.wallValue (J.p.wall t) ≠ 0) {p : Sph} (hp : p ∈ cutOf J .redraw t D) : dn J D p ∉ J.e.near (10 * J.L) := fun k => by
  have hL := hJ.pos
  have hg : cutOf J .redraw t D = (J.A.edge J.h t).gate J.e (J.deep D) := by unfold cutOf; rw [flank_some h]; rfl
  rw [hg] at hp
  obtain ⟨z, hz, e⟩ := mem_gate.1 hp
  have hb : dn J D p ∈ band 0 (J.L / 2) := (hJ.valid.2.1 J.h t h).2.1 ⟨z, hz.1, e⟩
  have he : ∃ e' : End, J.e ≠ e' := by
    cases J.e
    · exact ⟨.top, by decide⟩
    · exact ⟨.bottom, by decide⟩
  obtain ⟨e', he'⟩ := he
  exact N11_4Tff.ends_apart he' (by linarith : (0 : ℝ) ≤ 10 * J.L + -J.L) k (band_sub e' (by linarith) hb)

/-- **The rest of the fixed flank.** -/
theorem tail_eq (hJ : J.OK) (h : J.e.wallValue (J.p.wall t) ≠ 0) (hc : halfChord c) (sc : c.Simple)
    (hf : J.flankOK (J.flank .redraw t) t D (D + (J.box .redraw).off) c) :
    ∃ s w, 0 < w ∧ w ≤ s ∧ s ≤ 1 ∧ (∀ u ∈ Icc 0 s, dn J D (frm J c u) ∈ lev J 5) ∧ frm J c s ∈ cutOf J .redraw t D ∧
      c.cutTo J.e (cutOf J .redraw t D) = seg (frm J c) 0 s ∧ farTail J .redraw c D t (J.edgePiece t) = seg (frm J c) s w := by
  have hL := hJ.pos
  obtain ⟨s, α, τ, T⟩ := exists_low hJ hc sc hf
  have hX := frm_cont J c
  have sI := T.sI
  have e1 := cutTo_eq (J := J) (c := c) (cutOf_closed hJ t D) sI T.cut T.after
  have hA : IsClosed (extendedLevel J.e (J.deep D + 10 * J.L)) := N14_1.isClosed_atLevel _
  obtain ⟨x, hx, h1, -, h3⟩ := seg_through (b := 0) hX sI I0 hA
  have ex : s + (0 - s) * x = s * (1 - x) := by ring
  rw [ex] at h3
  have e10 : -((-10 : ℝ) * J.L) = 10 * J.L := by ring
  -- the level is met
  obtain ⟨v, hv, -, -, hl⟩ := first_time J (a := -10) (path_cont J D c) sI (path_ends hc).1 (by
    unfold lev; rw [e10]; exact gate_off hJ h T.cut)
  rw [e10] at hl
  have hl' : frm J c v ∈ extendedLevel J.e (J.deep D + 10 * J.L) := (level_dn hL).2 hl
  have hv0 : 0 < v := hv.1.lt_of_ne fun k => by
    rw [← k, frm_zero hc] at hl'
    have h2 := ((level_near hL).1 hl').1
    refine h2 ((mem_near J).2 ⟨fun k => ?_, ?_⟩)
    · exact OnePoint.coe_ne_infty _ (N11_4Tfa.turn_inj J.e k)
    · unfold rad; rw [turn_turn]; show ‖(0 : ℂ)‖ < _; rw [norm_zero]; exact Real.exp_pos _
  have hs0 : 0 < s := hv0.trans_le hv.2
  have hx1 : x < 1 := by
    refine hx.2.lt_of_ne fun k => ?_
    have yI : 1 - v / s ∈ I := ⟨sub_nonneg.2 ((div_le_one hs0).2 hv.2), by linarith [div_pos hv0 hs0]⟩
    refine h1 (1 - v / s) yI (by rw [k]; linarith [div_pos hv0 hs0]) ?_
    have : s + (0 - s) * (1 - v / s) = v := by field_simp; ring
    rw [this]; exact hl'
  refine ⟨s, s * (1 - x), mul_pos hs0 (by linarith), by nlinarith [hx.1], sI.2, T.near, T.cut, e1, ?_⟩
  unfold farTail
  rw [e1, seg_rev hX I0 sI]
  exact h3

/-! ### The ray -/

/-- The ray from `p` to the end point, with the clock. -/
def ray (e : End) (p : Sph) (r : ℝ) : Sph := e.turn (dilation r (e.turn p))

theorem endRay_eq (e : End) (p : Sph) : endRay e p = ray e p '' Icc 0 1 := by
  ext q
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem ray_one (e : End) (p : Sph) : ray e p 1 = p := by
  unfold ray
  have : ∀ q : Sph, dilation 1 q = q := fun q => by
    induction q using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (((1 : ℝ) : ℂ) * z) = pt z; rw [Complex.ofReal_one, one_mul]
  rw [this, turn_turn]

theorem ray_cont (e : End) (p : Sph) : Continuous (ray e p) := by
  refine (continuous_turn e).comp ?_
  induction e.turn p using OnePoint.rec with
  | infty => exact continuous_const
  | coe z => exact OnePoint.continuous_coe.comp ((Complex.continuous_ofReal).mul continuous_const)

theorem ray_pt {p : Sph} (hp : p ≠ farPt J) (r : ℝ) : ray J.e p r = J.e.turn (pt ((r : ℂ) * value (J.e.turn p))) := by
  unfold ray; rw [turn_pt J hp]; rfl

theorem ray_zero {p : Sph} (hp : p ≠ farPt J) : ray J.e p 0 = J.e.turn (pt 0) := by rw [ray_pt hp, Complex.ofReal_zero, zero_mul]

/-- The ray stays in the windows. -/
theorem ray_near {p : Sph} {d r : ℝ} (hp : p ∈ J.e.near d) (hr : r ∈ I) : ray J.e p r ∈ J.e.near d := by
  have h := (mem_near J).1 hp
  rw [ray_pt h.1]
  refine (mem_near J).2 ⟨fun k => OnePoint.coe_ne_infty _ (N11_4Tfa.turn_inj J.e k), ?_⟩
  unfold rad
  rw [turn_turn]
  show ‖(r : ℂ) * value (J.e.turn p)‖ < _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans_lt h.2

/-- It meets the end point only at the end. -/
theorem ray_ne {p : Sph} (hp : p ≠ farPt J) (hp0 : p ≠ J.e.turn (pt 0)) {r : ℝ} (hr : 0 < r) : ray J.e p r ≠ J.e.turn (pt 0) := fun k => by
  rw [ray_pt hp] at k
  have h1 : (r : ℂ) * value (J.e.turn p) = 0 := OnePoint.coe_injective (N11_4Tfa.turn_inj J.e k)
  have h2 := (mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 hr.ne')
  refine hp0 ?_
  rw [← turn_turn J.e p, turn_pt J hp, h2]

theorem turn_cl {e : End} {p : Sph} (hp : p ∈ closure half) : e.turn p ∈ closure half :=
  map_mem_closure (continuous_turn e) hp fun _ hq => (N11_4F.turn_mem_half e _).2 hq

theorem ray_half {p : Sph} (hp : p ∈ closure half) (hp' : p ≠ farPt J) {r : ℝ} (hr : 0 ≤ r) : ray J.e p r ∈ closure half := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, ray_zero hp']; exact turn_cl zero_mem_closure_half
  · exact turn_cl (N11_4Tff.dil_cl h (turn_cl hp))

end IGBlueprint.Lib.N11_4Tgm
