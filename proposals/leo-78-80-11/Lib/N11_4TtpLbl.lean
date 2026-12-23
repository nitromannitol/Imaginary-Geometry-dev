import IGBlueprint.Lib.N11_4TfaCut
import IGBlueprint.Lib.N11_4TfaArm
import IGBlueprint.Lib.N11_4TffLev

/-! # Node 11.4, the tip of the path of a middle chord: what the labels say

`tip_path`: the path up to its end, on a clock on which it comes to its end only at the time `1` (it stops at its first visit of `w`).
`tip_box`: the end lies in the box, so in the half plane and near the first end. `one_off`: one of the two flanks misses it. For the shape `redraw` with two
shields this is the separation of the two central arcs; that a chord uses the middle label is not needed. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Ttp
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa

local notation "I" => unitInterval

variable {J J₀ J₁ : Junction} {κ : Shape} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- **The path up to its end.** -/
theorem tip_path (hJ : J.OK) (hκ : J.allows κ) {h : ℝ} {P : Curve} (hf : (J.box κ).F.front (zoomEnd J.e h P)) :
    zm J.e h P.finish ∈ (J.box κ).F.box.w ∧
      ∃ g : ℝ → Sph, ContinuousOn g I ∧ g '' I = P.trace ∧ g 1 = P.finish ∧ ∀ v ∈ Ico (0 : ℝ) 1, g v ≠ g 1 := by
  have hV := (box_data hJ hκ).1.valid
  obtain ⟨h1, h2, h3, -⟩ := hf
  obtain ⟨-, hKv, hKw, -⟩ := hV.2.2.2.2.2.2.2.1 _ h3
  set z := zoomEnd J.e h P with hz
  have zr := N11_3Fin.run_cont z
  have hd := zm_cont J.e h
  have ef : z.finish = zm J.e h P.finish := N62_6Fin.finish_map' hd.continuousOn
  have et : z.trace = zm J.e h '' P.trace := N30_2Trace.trace_map _ hd
  obtain ⟨T, σ, C, -⟩ := exists_cut hV.1 z
  have hσ : σ ∈ I := ⟨C.σ_mem.1, C.σ_mem.2.trans C.T_mem.2⟩
  have e0 : z = seg z.run 0 T := h1.trans C.toW
  have e1 : z.run T = z.finish := by
    have := (seg_ends zr I0 C.T_mem).2
    rw [← e0] at this; exact this.symm
  have e2 : z.trace = z.run '' Icc 0 T := by
    have := seg_trace zr I0 C.T_mem
    rwa [← e0, uIcc_of_le C.T_mem.1] at this
  -- the crossing starts on `v` and ends on `w`
  have hT : 0 < T := C.T_mem.1.lt_of_ne fun h0 => by
    have s0 : σ = 0 := le_antisymm (C.σ_mem.2.trans h0.symm.le) C.σ_mem.1
    rw [C.cross] at hKv hKw
    rw [(seg_ends zr hσ C.T_mem).1, s0] at hKv
    rw [(seg_ends zr hσ C.T_mem).2, ← h0] at hKw
    obtain ⟨a, ⟨ha, ha0⟩, ea⟩ := hKv
    obtain ⟨b, ⟨hb, hb0⟩, eb⟩ := hKw
    have := hV.1.2.1 ha hb (ea.trans eb.symm)
    rw [this, hb0] at ha0
    norm_num at ha0
  set up : SphereMap := dilation (Real.exp (J.e.sign * h)) with hup
  have hupc : Continuous up := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have back : ∀ q, up (zm J.e h q) = q := fun q => IGBlueprint.Lib.N11_4.dil_cancel _ q
  have hm : ∀ v ∈ I, T * v ∈ I := fun v hv => unitInterval.mul_mem C.T_mem hv
  have g1 : up (z.run (T * 1)) = P.finish := by rw [mul_one, e1, ef, back]
  refine ⟨ef ▸ h2, fun v => up (z.run (T * v)), hupc.comp_continuousOn (zr.comp (by fun_prop) hm), ?_, g1, fun v hv e => ?_⟩
  · have e3 : P.trace = up '' z.trace := by
      rw [et, image_image]; simp only [back, image_id']
    rw [e3, e2]
    ext q; constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, ⟨T * v, ⟨(hm v hv).1, mul_le_of_le_one_right hT.le hv.2⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨v / T, ⟨div_nonneg hv.1 hT.le, (div_le_one hT).2 hv.2⟩, ?_⟩
      show up (z.run (T * (v / T))) = _
      rw [mul_div_cancel₀ _ hT.ne']
  · have e4 : z.run (T * v) = z.run (T * 1) := N6_5.dilation_inj (Real.exp_pos _).ne' e
    refine C.w_off _ (hm v ⟨hv.1, hv.2.le⟩) (mul_lt_of_lt_one_right hT hv.2) ?_
    rw [e4, mul_one, e1]; exact h2

/-- The end lies in the half plane, near the first end. -/
theorem tip_box (hJ : J.OK) (hκ : J.allows κ) {h : ℝ} {p : Sph} (hp : zm J.e h p ∈ (J.box κ).F.box.w) :
    p ∈ half ∧ p ∈ J.e.near (-(4 * J.L) + h) := by
  have hL := hJ.pos
  obtain ⟨w, hw, e⟩ := hp
  have ha : zm J.e h p ∈ (J.box κ).F.box.area := e ▸ ⟨w, hw.1, rfl⟩
  refine ⟨?_, (zm_near _ _ _ _).1 (N11_4.band_near J.e (by linarith) (N11_4Tff.box_area hJ hκ ha))⟩
  have h1 := IGBlueprint.Lib.N11_4.dil_half (t := J.e.sign * h) ((box_data hJ hκ).1.valid.1.2.2 ha)
  rwa [show dilation (Real.exp (J.e.sign * h)) (zm J.e h p) = p from IGBlueprint.Lib.N11_4.dil_cancel _ p] at h1

/-- A flank along the wall misses the end. -/
theorem wall_off (hJ : J.OK) {t : Side} {D h : ℝ} {c : Curve} (hf : J.flankOK none t D h c) {p : Sph} (hh : p ∈ half)
    (hn : p ∈ J.e.near (-(4 * J.L) + h)) : p ∉ c.trace := fun hc =>
  half_no_ray hh ((hf : c.trace ∩ J.e.near (h - 20 * J.L) ⊆ closure t.physicalRay) ⟨hc, near_mono (by linarith [hJ.pos]) hn⟩)

/-- A shield which goes through the box does this on its central arc. -/
theorem shield_arc (hJ : J.OK) (hG : ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → Go J t ∧ (J.edgeK J.h t).Nonempty) {t : Side} {D : ℝ} {c : Curve}
    (hc : halfChord c) (sc : c.Simple) (hf : J.flankOK (J.flank .redraw t) t D (D + (J.box .redraw).off) c) {p : Sph}
    (hp : zm J.e (D + (J.box .redraw).off) p ∈ (J.box .redraw).F.box.w) (hpc : p ∈ c.trace) : dn J D p ∈ arcQ J t := by
  have hL := hJ.pos
  obtain ⟨N, ε, X⟩ := exists_fixed hJ hG
  obtain ⟨s, τ, T, S, -⟩ := chord_strand hJ X t hc sc hf
  obtain ⟨u, hu, rfl⟩ := (trace_path J c).1 hpc
  have hb : N11_4Rdg.shiftH J (dn J D (c.run (dir J u))) ∈ (J.mid J.i).box.area := by
    rw [shift_dn]
    obtain ⟨w, hw, e⟩ := hp
    exact e ▸ ⟨w, hw.1, rfl⟩
  have h1 : dn J D (c.run (dir J u)) ∈ lev J 15 := by
    refine (dn_near _ _ _ _).2 (near_mono ?_ (tip_box hJ (κ := .redraw) trivial hp).2)
    have h2 : J.deep D ≤ D + J.L := by
      have := mul_le_mul_of_nonneg_right (max_le_one hJ) hL.le
      show D + _ * J.L ≤ _
      linarith
    have h3 : D ≤ D + (J.box .redraw).off := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg J.a) hL.le)
    linarith
  rcases le_total u s with h2 | h2
  · exact absurd (S.early u ⟨hu.1, h2⟩) (box_hid hJ t hb)
  · rcases le_total u T with h3 | h3
    · exact S.arc u ⟨h2, h3⟩ (lev_cap J 20 (lev_mono hL (by norm_num) h1))
    · exact absurd h1 (S.far u ⟨h3, hu.2⟩)

/-- **One of the two flanks misses the end of the path.** -/
theorem one_off (hJ : J₀.OK) (hκ : J₀.allows κ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hx : ∀ t, halfChord (x.c t) ∧ (x.c t).Simple) :
    ∃ t, x.P.finish ∉ (x.c t).trace := by
  have hw := (tip_path hJ hκ ok.front).1
  obtain ⟨hh, hn⟩ := tip_box hJ hκ hw
  have key : ∀ t, J₀.flank κ t = none → ∃ t, x.P.finish ∉ (x.c t).trace := fun t h => ⟨t, wall_off hJ (h ▸ ok.flanks₀ t) hh hn⟩
  cases κ with
  | free => exact key .left rfl
  | walk s => exact key s (ite_eq_left rfl)
  | redraw =>
    by_cases h : ∀ t, J₀.e.wallValue (J₀.p.wall t) ≠ 0
    · by_contra hno
      push Not at hno
      have hG : ∀ t, J₀.e.wallValue (J₀.p.wall t) ≠ 0 → Go J₀ t ∧ (J₀.edgeK J₀.h t).Nonempty := fun t ht =>
        ⟨(use_go hJ ht (hx t).1 (hx t).2 (ok.flanks₀ t)).1, (use_go hJ ht (hx t).1 (hx t).2 (ok.flanks₀ t)).2.1⟩
      have ha := fun t => shield_arc hJ hG (hx t).1 (hx t).2 (ok.flanks₀ t) hw (hno t)
      exact disjoint_left.1 (arcQ_disj hJ (show Side.left ≠ Side.right by decide)) (ha .left) (ha .right)
    · push Not at h
      obtain ⟨t, ht⟩ := h
      exact key t (flank_none ht)

end IGBlueprint.Lib.N11_4Ttp
