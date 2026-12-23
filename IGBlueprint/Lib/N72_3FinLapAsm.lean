import IGBlueprint.Lib.N72_3FinLapMap
import IGBlueprint.Lib.N72_3FinBan
import IGBlueprint.Lib.N44_1FinBac

/-!
# Node 72.3: `LapStep`

`up_free`, `line_off`: the hypotheses of `N72_3FinLapUni` for the band of the lifted path. Then the clauses of `Old`, and `lapStep`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N23_1Fin (AllGen)

namespace Lap

theorem Wl.up_add {A : ℝ → ℂ} {a : ℝ} (W : Wl A a) (n : ℤ) {z : ℂ} (hz : z ∈ upSet (gam A a)) : z + 2 * π * n ∈ upSet (gam A a) := by
  obtain ⟨M, hM0, hM⟩ := W.bdd
  obtain ⟨o1, o2, d, c, -, -, ⟨Y, hY⟩, -⟩ := W.line.sides
  have h1 : IsPreconnected {z : ℂ | M < z.im} := ((convex_Ioi M).is_linear_preimage Complex.imLm.isLinear).isPreconnected
  have h2 : {z : ℂ | M < z.im} ⊆ upSet (gam A a) := by
    refine h1.subset_left_of_subset_union o1 o2 d (fun z hz => ?_) ⟨((max Y (M + 1) : ℝ) : ℂ) * Complex.I, ?_, hY _ (le_max_left _ _)⟩
    · rw [c]; rintro ⟨t, rfl⟩; exact absurd ((le_abs_self _).trans_lt (W.im_lt hM t)) (not_lt.2 (le_of_lt hz))
    · show M < (((max Y (M + 1) : ℝ) : ℂ) * Complex.I).im
      have := le_max_right Y (M + 1)
      simp only [Complex.im_ofReal_mul, Complex.I_im, mul_one]; linarith
  have him : ∀ y : ℝ, M < y → (y : ℂ) * Complex.I ∈ upSet (gam A a) ∧ (y : ℂ) * Complex.I + 2 * π * n ∈ upSet (gam A a) := fun y hy => by
    refine ⟨h2 (by show M < _; simpa using hy), h2 ?_⟩
    show M < ((y : ℂ) * Complex.I + 2 * π * n).im
    rw [show (2 * π * n : ℂ) = ((2 * π * n : ℝ) : ℂ) by push_cast; ring, Complex.add_im, Complex.ofReal_im]; simpa using hy
  refine side_map W.line W.line (Homeomorph.addRight (2 * π * n : ℂ)) ?_ (S := upSet (gam A a)) (T := downSet (gam A a)) (Or.inl ⟨rfl, rfl⟩)
    ⟨_, ⟨_, (him (M + 1) (by linarith)).1, rfl⟩, (him (M + 1) (by linarith)).2⟩ ⟨z, hz, rfl⟩
  ext w; constructor
  · rintro ⟨v, hv, rfl⟩; exact W.range_add n hv
  · intro hw
    refine ⟨w + 2 * π * ((-n : ℤ) : ℂ), W.range_add (-n) hw, ?_⟩
    show w + 2 * π * ((-n : ℤ) : ℂ) + 2 * π * n = w
    push_cast; ring

variable {p : ConeProfile} {r : Radial} (h : Good p r)
include h

theorem gm_exp (s : ℝ) : Complex.exp (Complex.I * gm p r s) = radialTip r.W ((T p r : ℝ) * s).toNNReal := by
  rw [show radialTip r.W _ = r.tip _ from rfl, ← h.lg_exp]
  congr 1; unfold gm; linear_combination (-lg p r s) * Complex.I_sq

theorem gm_tip {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Complex.exp (Complex.I * gm p r s) ∈ radialTip r.W '' Icc 0 (T p r) := by
  rw [gm_exp h]
  refine ⟨_, ⟨zero_le, ?_⟩, rfl⟩
  rw [Real.toNNReal_le_iff_le_coe]
  exact mul_le_of_le_one_right (T p r).2 hs.2

theorem em_zero : em r.W (T p r) 0 = gm p r 1 := by
  unfold em gm lg N23_1.radialCoverTip
  rw [mul_one, Real.toNNReal_coe, mul_zero, add_zero]; linear_combination (N23_1.radialCoverInv r.W (T p r) (r.W (T p r))) * Complex.I_sq

variable {W : BankPair} (hW : W.encloses (old p r)) {q : ℝ} (L : Loop (gm p r) q) {a : ℝ} (hA : Wl (wal W .right) a) (e : wal W .right a = gm p r q)
include hW L hA e

theorem up_free : ∀ w ∈ upSet (gam (wal W .right) a), Complex.exp (Complex.I * w) ∉ radialTip r.W '' Icc 0 (T p r) := by
  rintro w hw ⟨t, ht, e1⟩
  have hT := h.T_pos
  have hs : ((t : ℝ) / T p r) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hT).2 ht.2⟩
  have e2 : Complex.exp (Complex.I * gm p r (t / T p r)) = Complex.exp (Complex.I * w) := by
    rw [gm_exp h, ← e1, mul_div_cancel₀ _ hT.ne', Real.toNNReal_coe]
  obtain ⟨n, e3⟩ := N23_1.deck_eq_of_cover_exp_eq e2
  refine band_low h hW L hA e (tr_cl h hW L hs) ?_
  rw [cu_dn, e3]; exact hA.up_add n hw

theorem line_off : ∀ w ∈ range (gam (wal W .right) a), Complex.exp (Complex.I * w) ∉ radialDomain r.W (T p r) := by
  intro w hw hd
  obtain ⟨u, hu, n, e1⟩ := hA.mem_range.1 hw
  obtain ⟨t, ht, e2⟩ := wal_gm h hW L .right (hA.sub hu)
  have e3 : Complex.exp (Complex.I * w) = Complex.exp (Complex.I * gm p r t) := by
    rw [e1, e2, show Complex.I * (gm p r t + 2 * π * n) = Complex.I * gm p r t + n * (2 * π * Complex.I) by ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [e3, (h.sound.gen.gen0 (T p r)).2.2.2.2.2] at hd
  exact (connectedComponentIn_subset _ _ hd).2 (gm_tip h ht)

theorem e_zero : em r.W (T p r) 0 = wal W .right 0 := by rw [em_zero h, wal_zero h hW L]

theorem e_left : em r.W (T p r) (-1) = wal W .right a :=
  em_left h.sound.gen hA (up_free h hW L hA e) (line_off h hW L hA e) (e_zero h hW L hA e)

theorem e_lap : (fun x : ℝ => em r.W (T p r) x) '' Icc (-1) 0 = wal W .right '' Icc 0 a :=
  em_lap h.sound.gen hA (up_free h hW L hA e) (line_off h hW L hA e) (e_zero h hW L hA e)

theorem e_image : em r.W (T p r) '' QuantumZipper.H = upSet (gam (wal W .right) a) :=
  em_image h.sound.gen hA (up_free h hW L hA e) (line_off h hW L hA e)

theorem dn_wal {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : dn (wal W .right u) = (W .right).run u := dn_cu (cl_ne h hW L (wal_mem u hu))

theorem E_real (x : ℝ) : Em r (T p r) (realPt x) = dn (em r.W (T p r) x) := Em_pt _

theorem E_lap : Em r (T p r) '' (realPt '' Icc (-1) 0) = (W .right).run '' Icc 0 a := by
  have h1 := e_lap h hW L hA e
  ext x; constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨u, hu, e1⟩ : em r.W (T p r) y ∈ wal W .right '' Icc 0 a := by rw [← h1]; exact ⟨y, hy, rfl⟩
    exact ⟨u, hu, by rw [E_real h hW L hA e, ← e1, dn_wal h hW L hA e (hA.sub hu)]⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨y, hy, e1⟩ : wal W .right u ∈ (fun x : ℝ => em r.W (T p r) x) '' Icc (-1) 0 := by rw [h1]; exact ⟨u, hu, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, by rw [E_real h hW L hA e, ← dn_wal h hW L hA e (hA.sub hu), ← e1]⟩

theorem E_inj : InjOn (Em r (T p r)) (closure half) := fun x hx y hy e1 => by
  by_cases hx0 : x = pole <;> by_cases hy0 : y = pole
  · rw [hx0, hy0]
  · obtain ⟨z, -, rfl⟩ := cl_im hy hy0
    rw [hx0, Em_pole, Em_pt] at e1; exact (dn_ne _ e1.symm).elim
  · obtain ⟨z, -, rfl⟩ := cl_im hx hx0
    rw [hy0, Em_pole, Em_pt] at e1; exact (dn_ne _ e1).elim
  · obtain ⟨z, hz, rfl⟩ := cl_im hx hx0
    obtain ⟨w, hw, rfl⟩ := cl_im hy hy0
    rw [Em_pt, Em_pt] at e1
    exact congrArg pt (em_inj h.sound.gen hA (up_free h hW L hA e) (line_off h hW L hA e) hz hw (dn_inj e1))

theorem E_image : Em r (T p r) '' half = dn '' upSet (gam (wal W .right) a) := by
  rw [← e_image h hW L hA e, image_image]
  show Em r (T p r) '' (pt '' QuantumZipper.H) = _
  rw [image_image]; exact image_congr fun z _ => Em_pt z

theorem E_half : Em r (T p r) '' half ⊆ half := by
  rw [E_image h hW L hA e]; rintro _ ⟨w, hw, rfl⟩; exact dn_half (hA.im_up hw)

theorem E_ext : Extended (Em r (T p r)) half (Em r (T p r) '' half) := by
  have hc := Em_cont (t := T p r) h.sound.gen
  have hh := N1_2.isRegion_half
  have ho : IsOpen (Em r (T p r) '' half) := by
    rw [E_image h hW L hA e]
    show IsOpen ((fun w : ℂ => exH (pt w)) '' upSet (gam (wal W .right) a))
    rw [← image_image (fun x => exH x) (fun w : ℂ => (pt w : Sph))]
    exact exH.isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ hA.line.sides.1)
  refine ⟨⟨hh, ⟨ho, hh.2.image _ (hc.mono subset_closure)⟩, ((E_inj h hW L hA e).mono subset_closure).bijOn_image, hc.mono subset_closure, fun z hz _ => ?_⟩, hc⟩
  have hz' : z ∈ QuantumZipper.H := half_im.1 hz
  have h1 : em r.W (T p r) z ∈ QuantumZipper.H := by
    have : em r.W (T p r) z ∈ upSet (gam (wal W .right) a) := by rw [← e_image h hW L hA e]; exact ⟨z, hz', rfl⟩
    exact hA.im_up this
  have h2 := N60_1Fin.exchange_hol.differentiableAt (QuantumZipper.isOpen_H.mem_nhds h1)
  have h3 := (em_diff (T := T p r) h.sound.gen).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz')
  have h4 : localCoord (Em r (T p r)) = localCoord exchange ∘ em r.W (T p r) := funext fun w => by
    show value (Em r (T p r) (pt w)) = _; rw [Em_pt]; rfl
  rw [h4]; exact h2.comp z h3

/-- The first piece of the right wall is the lap. -/
theorem wall_split : W .right = ((linePiece 0 (-1)).map (Em r (T p r))).join ((W .right).part a 1) := by
  have hs := (hW.1.1 .right).1
  have ha := hA.mem
  have hl : Continuous fun t : ℝ => realPt (0 + t * (-1 - 0)) := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hl.continuousOn
  have hli : InjOn (fun t : ℝ => (realPt (0 + t * (-1 - 0)) : Sph)) (Icc 0 1) := fun t _ t' _ e1 => by
    have : (0 + t * (-1 - 0) : ℝ) = 0 + t' * (-1 - 0) := Complex.ofReal_injective (OnePoint.coe_injective e1)
    linarith
  have l1 : (linePiece 0 (-1)).Simple := hφ.simple hli
  have l2 : (linePiece 0 (-1)).trace = realPt '' Icc (-1) 0 := by
    rw [show (linePiece 0 (-1)).trace = _ from hφ.trace]
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, by show realPt _ = _; congr 1; ring⟩
  have l3 : (linePiece 0 (-1)).trace ⊆ closure half := by rw [l2]; rintro _ ⟨y, -, rfl⟩; exact N9_8.realPt_mem_closure_half y
  have hc := (Em_cont (t := T p r) h.sound.gen).mono l3
  have hm := N7_4Fin.map_facts' hc
  have key : (linePiece 0 (-1)).map (Em r (T p r)) = (W .right).part 0 a := by
    refine N44_1Fin.BacAux.simple_same (N7_4Fin.simple_map' l1 hc ((E_inj h hW L hA e).mono l3)) (N43_4Fin.part_simple hs ha.1 ha.2) ?_ ?_
    · rw [hm.2.2, l2, E_lap h hW L hA e, N60_4Fin.part_tr _ le_rfl ha.1.le ha.2]
    · rw [N60_4Fin.part_start]
      show ((linePiece 0 (-1)).map (Em r (T p r))).run 0 = _
      rw [hm.1, show (linePiece 0 (-1)).run 0 = _ from hφ.start]
      show Em r (T p r) (realPt (0 + 0 * (-1 - 0))) = _
      rw [zero_mul, add_zero, E_real h hW L hA e, Complex.ofReal_zero, e_zero h hW L hA e, dn_wal h hW L hA e ⟨le_rfl, zero_le_one⟩]
  rw [key, N60_4Fin.join_adj _ ha.1.le ha.2, N60_4Fin.part_all]

theorem E_end : Em r (T p r) (realPt 0) = dn (gm p r 1) := by rw [E_real h hW L hA e, Complex.ofReal_zero, em_zero h]

theorem E_neg : Em r (T p r) (realPt (-1)) = dn (gm p r q) := by
  rw [E_real h hW L hA e, ← e, ← e_left h hW L hA e]; push_cast; rfl

theorem band_meet : W.closed ∩ Em r (T p r) '' closure half = Em r (T p r) '' (realPt '' Icc (-1) 0) := by
  have ha1 := hA.sub (t := a) ⟨hA.mem.1.le, le_rfl⟩
  apply Subset.antisymm
  · rintro x ⟨hx, z, hz, rfl⟩
    by_cases hp : z = pole
    · subst hp; exact (cl_ne h hW L hx Em_pole).elim
    obtain ⟨w, hw, rfl⟩ := cl_im hz hp
    have h1 := band_low h hW L hA e hx
    have h2 := cl_mem h hW L hx
    rw [Em_pt, cu_dn] at h1 h2
    have hw0 : ¬ 0 < w.im := fun h3 => h1 (by rw [← e_image h hW L hA e]; exact ⟨w, h3, rfl⟩)
    have e1 : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using le_antisymm (not_lt.1 hw0) hw)
    have h3 := em_real h.sound.gen hA (up_free h hW L hA e) (line_off h hW L hA e) w.re
    rw [← e1] at h3
    obtain ⟨u, hu, n, e2⟩ := hA.mem_range.1 h3
    have m1 := cl_mem h hW L (wal_mem (W := W) (s := .right) u (hA.sub hu))
    have key : ∃ u ∈ Icc 0 a, em r.W (T p r) w = wal W .right u := by
      rcases lt_trichotomy n 0 with h4 | h4 | h4
      · refine ⟨a, ⟨hA.mem.1.le, le_rfl⟩, ?_⟩
        rw [e]
        exact (L.twice (n := -n) (by omega) h2 (by rw [e2]; push_cast; rw [mul_neg, add_neg_cancel_right]; exact m1)).2
      · subst h4; exact ⟨u, hu, by rw [e2]; simp⟩
      · obtain ⟨h5, h6⟩ := L.twice (n := n) (by omega) m1 (by rw [show cu ((W .right).run u) = wal W .right u from rfl, ← e2]; exact h2)
        refine ⟨0, ⟨le_rfl, hA.mem.1.le⟩, ?_⟩
        rw [wal_zero h hW L, L.fin, e2, show wal W .right u = gm p r q from h6, h5]; simp
    obtain ⟨v, hv, e3⟩ := key
    rw [E_lap h hW L hA e, Em_pt, e3, dn_wal h hW L hA e (hA.sub hv)]
    exact ⟨v, hv, rfl⟩
  · intro x hx
    refine ⟨?_, image_mono (by rintro _ ⟨y, -, rfl⟩; exact N9_8.realPt_mem_closure_half y) hx⟩
    rw [E_lap h hW L hA e] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    exact wal_mem u (hA.sub hu)

theorem cone_cl {x : Sph} (hx : x ∈ W.closed) : coneProjection x = pt (Complex.exp (Complex.I * cu x)) := by
  conv_lhs => rw [← dn_cu (cl_ne h hW L hx)]
  exact cone_dn _

theorem band_once {x y : Sph} (hx : x ∈ W.closed) (hy : y ∈ W.closed) (e1 : coneProjection x = coneProjection y) :
    x = y ∨ x ∈ ({Em r (T p r) (realPt 0), Em r (T p r) (realPt (-1))} : Set Sph) := by
  rw [cone_cl h hW L hA e hx, cone_cl h hW L hA e hy] at e1
  obtain ⟨n, e2⟩ := N23_1.deck_eq_of_cover_exp_eq (OnePoint.coe_injective e1)
  have m1 := cl_mem h hW L hx
  have m2 := cl_mem h hW L hy
  have n1 := cl_ne h hW L hx
  rcases lt_trichotomy n 0 with h4 | h4 | h4
  · right; right
    have h5 := (L.twice (n := -n) (by omega) m1 (by rw [e2]; push_cast; rw [mul_neg, add_neg_cancel_right]; exact m2)).2
    show x = _
    rw [E_neg h hW L hA e, ← h5, dn_cu n1]
  · left; subst h4
    exact cu_inj n1 (cl_ne h hW L hy) (by rw [e2]; simp)
  · right; left
    obtain ⟨h5, h6⟩ := L.twice (n := n) (by omega) m2 (by rw [← e2]; exact m1)
    rw [E_end h hW L hA e, L.fin, ← h6, show cu y + 2 * π = cu x by rw [e2, h5]; simp, dn_cu n1]

theorem band_off {x : Sph} (hx : x ∈ W.closed) : coneProjection x ∉ pt '' r.dom (T p r) := by
  rw [cone_cl h hW L hA e hx]
  rintro ⟨z, hz, e1⟩
  refine band_low h hW L hA e hx ?_
  rw [← up_eq h.sound.gen hA (up_free h hW L hA e) (line_off h hW L hA e)]
  show _ ∈ radialDomain r.W (T p r)
  rw [← OnePoint.coe_injective e1]; exact hz

end Lap

/-- **The lap.** The band at the increasing collision lies along the lifted domain exactly on the first piece of its right wall. -/
theorem lapStep : LapStep := by
  intro p r W h hW
  obtain ⟨q, L⟩ := Lap.gm_loop h
  obtain ⟨a, hA, e⟩ := Lap.cut_right h hW L
  have g := h.sound.gen
  refine ⟨Lap.Em r (T p r), (W .right).part a 1, Lap.chart_ext g, Lap.E_ext h hW L hA e, Lap.E_inj h hW L hA e, Lap.Em_pole, Lap.E_half h hW L hA e,
    Lap.Em_cover g, h.old_lift.start, ?_, h.old_lift.map, hW, Lap.wall_split h hW L hA e, ?_, Lap.band_meet h hW L hA e,
    fun x hx y hy e1 => Lap.band_once h hW L hA e hx hy e1, fun x hx => Lap.band_off h hW L hA e hx⟩
  · rw [Lap.old_fin h, Lap.E_end h hW L hA e]
  · rw [N60_4Fin.part_start, Lap.E_neg h hW L hA e, ← e, Lap.dn_wal h hW L hA e (hA.sub ⟨hA.mem.1.le, le_rfl⟩)]

end IGBlueprint.Lib.N72_3Fin
