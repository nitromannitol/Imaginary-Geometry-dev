import IGBlueprint.Lib.N48_2FinMen
import IGBlueprint.Lib.N48_2FinOpn
import IGBlueprint.Lib.N48_3FinAsm
import IGBlueprint.Lib.N48_3FinClk
import IGBlueprint.Lib.N36_2FinMks
import IGBlueprint.Lib.N36_2FinOrd

/-!
# Node 48.2: the reversed curve of a disk up to a mark

`left_eq`: the open past of a mark is the complement of the future path. `Rv A₀ B`: the curve `B` is the image of `A₀` under the exchange, with
the reversed time, and is at the pole at its end only. `Rv.cut`: the piece of `B` up to a label can be cut. `Rv.mem`: this piece is the part of
`A₀` after the mark. `Rv.mem_iff`: in the plane, this piece is the future path of the mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (Geo Sites wls)
open IGBlueprint.Lib.N36_2Fin (Lnk fw um fw_iff fw_lt fw_one fw_usr usr usr_mem usr_inv usr_lt_iff inv_nonneg vis)

local notation "I" => unitInterval

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i m : ℕ} {l : Lens}

/-- **The open past of a mark is the complement of its future.** -/
theorem left_eq (G : Geo k q L R c) (hS : Sites q u) (m : ℕ) :
    points (c.openSide (q m) .left) = (c.η '' Ici (c.through (q m)))ᶜ := by
  obtain ⟨E, E', W, F, -, -⟩ := G.world
  have hm := mem_range_self (f := q) m
  obtain ⟨d, hd⟩ := W.alt _ hm
  have hD : Dense (range q) := N32_1Fin.dense_dy.mono hS.dy
  obtain ⟨h1, -, -, h2, h3⟩ := N32_3Fin.sideStep k E E' _ W hS.dy c _ F _ hm d hd
  have h4 := N32_3Fin.tr_closure W hm hd
  have oL := N32_1Fin.open_lf W hm d
  have oR := N32_1Fin.open_rt W hm d
  rw [h1, N32_3Fin.future_eq W hD F hm hd,
    (N32_3Fin.split_left oR oL h3.symm ((union_comm _ _).trans h2) (h4.trans inter_subset_right) (h4.trans inter_subset_left)).1, compl_compl]

theorem exch_exch (x : Sph) : exchange (exchange x) = x := N3_2.exchange_exchange x

theorem exch_inj {x y : Sph} (h : exchange x = exchange y) : x = y := by rw [← exch_exch x, h, exch_exch]

theorem exch_pt {z : ℂ} (hz : z ≠ 0) : exchange (pt z) = pt (-z⁻¹) := N6_3.exchange_pt hz

/-- The curve `B` is the reversed image of `A₀` under the exchange. -/
structure Rv (A₀ B : Curve) : Prop where
  clock : ∃ e : I ≃o I, ∀ t : I, B.run (e t) = exchange (A₀.run (1 - t))
  start : B.start = pt 0
  pole : B.times pole = {1}
  trace : B.trace = closure half
  dns : ∀ a b : I, a < b → ∃ t, a < t ∧ t < b ∧ B.run t ∈ half

namespace Rv
variable {A₀ B : Curve} {f : SphereMap} {V : Set Sph} {g : I → I} {ℓ : ℂ}

theorem time (h : Rv A₀ B) (hℓ : ℓ ∈ H) : B.firstTime {pt ℓ} ∈ Ioo (0 : ℝ) 1 ∧ B.run (B.firstTime {pt ℓ}) = pt ℓ := by
  have h1 : B.firstTime {pt ℓ} ∈ B.times (pt ℓ) := N36_2Fin.tau_mem h.trace hℓ
  refine ⟨⟨lt_of_le_of_ne h1.1.1 fun e => ?_, lt_of_le_of_ne h1.1.2 fun e => ?_⟩, h1.2⟩
  · have h2 := h1.2
    rw [← e, show B.run 0 = pt 0 from h.start] at h2
    have h3 : (0 : ℂ) = ℓ := OnePoint.coe_injective h2
    exact N43_5Fin.ne_zero_of_H hℓ h3.symm
  · have h2 := h1.2
    have h3 : (1 : ℝ) ∈ B.times IGBlueprint.pole := by rw [h.pole]; rfl
    rw [e, h3.2] at h2
    exact OnePoint.infty_ne_coe _ h2

theorem tr_eq (h : Rv A₀ B) (hℓ : ℓ ∈ H) : (B.byLabel ℓ).trace = B.run '' Icc 0 (B.firstTime {pt ℓ}) :=
  N15_1.trace_part B le_rfl (h.time hℓ).1.1.le (h.time hℓ).1.2.le

/-- **The piece up to a label can be cut.** -/
theorem cut (h : Rv A₀ B) (hℓ : ℓ ∈ H) : Cut (B.byLabel ℓ) := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := h.time hℓ
  have hrun : ∀ v ∈ I, (B.byLabel ℓ).run v = B.run (B.firstTime {pt ℓ} * v) := fun v hv => N48_3Fin.part_run B ⟨h0.le, h1.le⟩ hv
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · rw [h.tr_eq hℓ]
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨h.trace ▸ ⟨t, ⟨ht.1, ht.2.trans h1.le⟩, rfl⟩, fun e => ?_⟩
    have h3 : t ∈ B.times IGBlueprint.pole := ⟨⟨ht.1, ht.2.trans h1.le⟩, e⟩
    rw [h.pole] at h3
    exact absurd ht.2 (not_le.2 (h3 ▸ h1))
  · show (B.byLabel ℓ).run 0 = _
    rw [hrun 0 ⟨le_rfl, zero_le_one⟩, mul_zero]; exact h.start
  · refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨a, b, ha, hb, hab, h3⟩ : ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ a < b ∧ ∀ t ∈ Ioo a b, dist r t < ε := by
      rcases le_or_gt r (1/2) with h4 | h4
      · refine ⟨r, min (r + ε) 1, hr.1, min_le_right _ _, lt_min (by linarith) (by linarith), fun t ht => ?_⟩
        rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]
        linarith [ht.2.trans_le (min_le_left _ _)]
      · refine ⟨max (r - ε) 0, r, le_max_right _ _, hr.2, max_lt (by linarith) (by linarith), fun t ht => ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht.2)]
        linarith [(le_max_left _ _).trans_lt ht.1]
    have m1 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → B.firstTime {pt ℓ} * x ∈ I := fun x hx hx' =>
      ⟨mul_nonneg h0.le hx, (mul_le_mul h1.le hx' hx zero_le_one).trans_eq (mul_one 1)⟩
    obtain ⟨t, h4, h5, h6⟩ := h.dns ⟨_, m1 a ha (hab.le.trans hb)⟩ ⟨_, m1 b (ha.trans hab.le) hb⟩ (Subtype.mk_lt_mk.2 (mul_lt_mul_of_pos_left hab h0))
    have h4 : B.firstTime {pt ℓ} * a < t := h4
    have h5 : (t : ℝ) < B.firstTime {pt ℓ} * b := h5
    have h7 : (t : ℝ) / B.firstTime {pt ℓ} ∈ Ioo a b := ⟨by rw [lt_div_iff₀ h0]; linarith, by rw [div_lt_iff₀ h0]; linarith⟩
    have h8 : (t : ℝ) / B.firstTime {pt ℓ} ∈ I := ⟨ha.trans h7.1.le, h7.2.le.trans hb⟩
    refine ⟨_, ⟨h8, ?_⟩, h3 _ h7⟩
    rw [hrun _ h8, mul_div_cancel₀ _ h0.ne']; exact h6

variable (K : Lnk A₀ f (fw c (q i)) V g)
include K

/-- **The piece is the part of `A₀` after the mark.** -/
theorem mem (h : Rv A₀ B) (hℓ : ℓ ∈ H) (G : Geo k q L R c) (hlt : c.through (q i) < c.through (q m)) (hq : f (exchange (pt ℓ)) = pt (q m)) {p : Sph} :
    p ∈ (B.byLabel ℓ).trace ↔ ∃ t : I, um c (q i) (q m) ≤ g t ∧ exchange (A₀.run t) = p := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := h.time hℓ
  obtain ⟨e, he⟩ := h.clock
  set s₀ : I := e.symm ⟨_, h0.le, h1.le⟩ with hs₀
  have es : (e s₀ : ℝ) = B.firstTime {pt ℓ} := by rw [hs₀, OrderIso.apply_symm_apply]
  have hsy : ∀ s : I, ((unitInterval.symm s : I) : ℝ) = 1 - s := fun s => rfl
  have h3 : (g (unitInterval.symm s₀) : ℝ) = um c (q i) (q m) := by
    refine (fw_iff G hlt _).1 ?_
    rw [← K.eq, hsy]
    have h4 := he s₀
    rw [es, h2] at h4
    rw [← hq, h4, exch_exch]
  rw [h.tr_eq hℓ]
  constructor
  · rintro ⟨r, hr, rfl⟩
    set s : I := e.symm ⟨r, hr.1, hr.2.trans h1.le⟩ with hs
    have er : (e s : ℝ) = r := by rw [hs, OrderIso.apply_symm_apply]
    refine ⟨unitInterval.symm s, ?_, by rw [hsy, ← he, er]⟩
    rw [← h3]
    refine K.mono.monotone (unitInterval.symm_le_symm.2 (e.le_iff_le.1 ?_))
    show (e s : ℝ) ≤ e s₀
    rw [er, es]; exact hr.2
  · rintro ⟨t, ht, rfl⟩
    refine ⟨e (unitInterval.symm t), ⟨(e _).2.1, ?_⟩, by rw [he, hsy, sub_sub_cancel]⟩
    rw [← es]
    refine e.le_iff_le.2 (?_ : unitInterval.symm t ≤ s₀)
    rw [← unitInterval.symm_symm s₀]
    refine unitInterval.symm_le_symm.2 (K.mono.le_iff_le.1 ?_)
    show (g _ : ℝ) ≤ g t
    rw [h3]; exact ht

/-- In the plane, the piece goes into the closed future of the mark. -/
theorem to_fut (h : Rv A₀ B) (hℓ : ℓ ∈ H) (G : Geo k q L R c) (hlt : c.through (q i) < c.through (q m)) (hq : f (exchange (pt ℓ)) = pt (q m))
    {p : Sph} (hp : p ∈ (B.byLabel ℓ).trace) : f (exchange p) = IGBlueprint.pole ∨ f (exchange p) ∈ pt '' (c.η '' Ici (c.through (q m))) := by
  obtain ⟨t, ht, rfl⟩ := (h.mem K hℓ G hlt hq).1 hp
  rw [exch_exch, K.eq]
  rcases (g t).2.2.eq_or_lt with h1 | h1
  · left; rw [h1, fw_one]
  · right
    rw [fw_lt h1]
    refine ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
    have h2 := inv_nonneg (g t).2.1 h1
    have h3 : usr (c.through (q m) - c.through (q i)) ≤ usr ((g t : ℝ)/(1 - g t)) := by rw [N36_2Fin.inv_usr h1]; exact ht
    have h4 := le_of_not_gt fun h5 => absurd h3 (not_le.2 ((usr_lt_iff h2 (sub_nonneg.2 hlt.le)).2 h5))
    show c.through (q m) ≤ _
    linarith

/-- **In the plane, the piece is the future path of the mark.** -/
theorem mem_iff (h : Rv A₀ B) (hℓ : ℓ ∈ H) (G : Geo k q L R c) (hlt : c.through (q i) < c.through (q m)) (hq : f (exchange (pt ℓ)) = pt (q m))
    (hV : IGBlueprint.pole ∉ V) {w : ℂ} (hw : w ∈ H) : pt w ∈ (B.byLabel ℓ).trace ↔ f (pt (-w⁻¹)) ∈ pt '' (c.η '' Ici (c.through (q m))) := by
  have h0 := N43_5Fin.ne_zero_of_H hw
  have hh : pt (-w⁻¹) ∈ half := ⟨_, inv_H hw, rfl⟩
  constructor
  · intro hp
    have h1 := h.to_fut K hℓ G hlt hq hp
    rw [exch_pt h0] at h1
    exact h1.resolve_left fun e => hV (e ▸ K.bij.mapsTo hh)
  · rintro ⟨_, ⟨r, hr, rfl⟩, e⟩
    have hr' : c.through (q i) ≤ r := hlt.le.trans hr
    have h2 : 0 ≤ r - c.through (q i) := sub_nonneg.2 hr'
    obtain ⟨t, h3, h4⟩ := K.hit hh (u := ⟨_, (usr_mem h2).1⟩) (by show fw c (q i) (usr _) = _; rw [fw_usr hr', e])
    refine (h.mem K hℓ G hlt hq).2 ⟨t, ?_, ?_⟩
    · rw [h3]
      refine le_of_not_gt fun h5 => ?_
      have h6 := (usr_lt_iff h2 (sub_nonneg.2 hlt.le)).1 h5
      have hr : c.through (q m) ≤ r := hr
      linarith
    · rw [h4, ← exch_pt h0, exch_exch]

end Rv
end IGBlueprint.Lib.N48_2Fin
