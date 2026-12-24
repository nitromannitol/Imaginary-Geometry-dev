import IGBlueprint.Lib.N14_1FinTrcChnArcFrm
import IGBlueprint.Lib.N14_1FinTrcTrfUpp

/-!
# The marks and the pockets of one chord

`one_mrks`: a mark at the origin goes into all pockets, a mark above the level `5 a` stays beyond all cuts. `one_poks`: the pockets of one chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N9_3Fin (ext Cht)
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not outS_dom outS_cht)

attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {s : Side} {P Q : Tst} {a : ℝ} {β : Bool → ℝ → Sph} {u v : ℂ → ℝ} {X : Curve} {d : ChordData} {c : Stage} {t : ℝ≥0} {ℓ : Curve}
  {κ : Bool → ℝ → ℂ} {y₁ y₀ : Bool → ℝ} {u₁ : ℝ} {e : Bool → ℝ} {τ : Bool → Side → ℝ} {k : Bool → Side → ℝ → ℂ} {b g : Bool → Side → ℝ}

/-- The word after the lower part. -/
theorem aft_word {E : EndBox} (hw : d.w.legal) (hA : Aft d E c t ℓ) : (d.after c t).w = c.reword d.w t ∧
    ∀ j, (d.after c t).w.atSide j = (d.w.atSide j).map fun p => (N7_3Fin.loc j c.toDrive.realDriver t p.1, p.2) := by
  have e1 := N11_3Fin.after_word hw.1 hA.use.good hA.use.word t
  obtain ⟨W, rfl, -, -, -, -, h4, -⟩ := hA.rat.reg.alive hA.pos (N65_1Fin.le_top' hA.rat.life t)
  exact ⟨e1, fun j => by rw [e1, h4, N7_3Fin.atSide_pushed]⟩

/-- The ends of the cuts on the wall are below the level `5 a`. -/
theorem One.end_low (h : One s Q β X d c t ℓ κ y₁ y₀ u₁ e) (hf : Frm s P Q a β u v) (i : Bool) : ¬ high (5 * a) (d.f (realPt (y₁ i))) := fun hh => by
  have h1 := h.val i 0 Bas.i0
  rw [(h.bas.cx i).zero, mul_zero] at h1
  have h2 := hf.uh _ hh
  rw [show (realPt (y₁ i) : Sph) = pt (y₁ i : ℂ) from rfl, h1, hf.u1 i 0 Bas.i0] at h2
  exact one_ne_zero h2

/-- On the wall the level increases. -/
theorem wall_high (hc : Cur s X) (hd : OutS s X d) {y y' : ℝ} (hy : y ∈ s.ray) (hy' : y' ∈ s.ray) (hle : |y| ≤ |y'|) {l : ℝ}
    (hh : high l (d.f (realPt y))) : high l (d.f (realPt y')) := by
  obtain ⟨r', hr', e'⟩ : d.f (realPt y') ∈ s.physicalRay := hd.ray ▸ ⟨_, ⟨y', hy', rfl⟩, rfl⟩
  obtain ⟨r, hr, e, h1⟩ := N14_1FinTrcFwd.wall_out hc hd hy hy' e'.symm hle
  by_contra hn
  rw [← e'] at hn
  rw [e] at hh
  exact N14_1FinTrcFwd.not_high_real (N14_1FinTrcFwd.ray_ne hr') (N14_1FinTrcFwd.ray_ne hr) h1 hn hh

theorem one_mrks (hf : Frm s P Q a β u v) (hc : Cur s X) (hd : OutS s X d) (hfar : Far (5 * a) d) (hA : Aft d Q.E c t ℓ)
    (h : One s Q β X d c t ℓ κ y₁ y₀ u₁ e) (hk : Cuts s (c.zipChart t) (slit c t) κ y₁ y₀ u₁ τ k b g) : Mrks (d.after c t) u b g := by
  intro j m hm
  rw [(aft_word hd.legal hA).2 j] at hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
  have hj : j = s := by
    rcases side_or s j with h1 | h1
    · exact h1
    · rw [h1, hd.only] at hp; exact absurd hp List.not_mem_nil
  subst hj
  have hfr : ∀ i, realPt (orb j j (y₁ i) (y₀ i)) ∉ slit c t '' I := fun i => h.bas.free i j (h.bas.orc i j).2.1 le_rfl
  have ho : ∀ i, orb j j (y₁ i) (y₀ i) = y₁ i := fun i => by unfold orb; exact ite_eq_left rfl
  have hp0 := N42_1Fin.ordered_side hd.legal.1 hp
  -- the images are beyond the feet
  have hin : ∀ i, |g i j| < |N7_3Fin.loc j c.toDrive.realDriver t p.1| ∧ N7_3Fin.loc j c.toDrive.realDriver t p.1 ∈ j.ray := fun i => by
    obtain ⟨x, hx, e1⟩ := hk.foot i j
    have h1 := mark_out hA.rat hA.pos (hk.sct i j).inn (by rw [e1]; exact h.bas.mid x (Ico_subset_Icc_self hx)) hp0
    have h2 : 0 < j.sign * g i j := (hk.sct i j).inn
    have h3 : N7_3Fin.loc j c.toDrive.realDriver t p.1 ∈ j.ray := h2.trans h1
    exact ⟨by rw [abs_ray (hk.sct i j).inn, abs_ray h3]; exact h1, h3⟩
  by_cases h0 : p.1 = 0
  · refine .inl fun i => ⟨(hin i).1, ?_⟩
    have hy := (h.bas.orc i j).2.1
    obtain ⟨-, h2⟩ := mark_iff hA.rat hA.pos (m := p.1) (hk.sct i j).out hy (hk.vb i j) (hfr i)
    have hne : p.1 ≠ orb j j (y₁ i) (y₀ i) := fun e1 => N14_1FinTrcFwd.ray_ne hy (e1.symm.trans h0)
    have h3 := (h2 hne).2 (by rw [h0, mul_zero]; exact hy)
    show |N7_3Fin.loc j c.toDrive.realDriver t p.1| < _
    rw [abs_ray (hin i).2, abs_ray (hk.sct i j).out]
    refine lt_of_le_of_ne h3 fun e1 => hne ?_
    exact mark_self hA.rat hA.pos (hk.sct i j).out hy (hk.vb i j) (hfr i) (mul_left_cancel₀ (by cases j <;> simp [Side.sign]) e1)
  · right
    have hpr : p.1 ∈ j.ray := lt_of_le_of_ne hp0 fun e1 => h0 (by
      rcases mul_eq_zero.1 e1.symm with h1 | h1
      · cases j <;> simp [Side.sign] at h1
      · exact h1)
    have hh := (hfar j p hp).resolve_left h0
    have hlt : ∀ i, |orb j j (y₁ i) (y₀ i)| < |p.1| := fun i => by
      rw [ho]
      by_contra hn
      exact h.end_low hf i (wall_high hc hd hpr (h.bas.end₁ i) (not_lt.1 hn) hh)
    obtain ⟨x, hx, -, e1, h1⟩ := hk.reach true j hpr (hlt true)
    have e2 : N7_3Fin.loc j c.toDrive.realDriver t p.1 = x := (mark_iff hA.rat hA.pos (m := p.1) hx hpr e1 h1).1 rfl
    refine ⟨fun i => ?_, fun x' hx' hle => ?_⟩
    · show _ ≤ |N7_3Fin.loc j c.toDrive.realDriver t p.1|
      rw [e2]
      exact ((hk.bas.slt.free_iff (hk.sct i j).out hx (hk.vb i j) (hfr i) e1 h1).2 (hlt i)).le
    · have hle' : |x| ≤ |x'| := by rw [← e2]; exact hle
      show ext u (d.f (c.zipChart t (realPt x'))) = 0
      rcases hle'.eq_or_lt with e3 | hl
      · rw [← ray_abs hx hx' e3, e1]; exact hf.uh _ hh
      · obtain ⟨z, hz, e4, -, h2⟩ := hk.bas.slt.mono j x x' hx hx' hl _ e1 h1
        rw [e4]; exact hf.uh _ (wall_high hc hd hpr hz h2.le hh)

/-- **The pockets of one chord.** -/
theorem one_poks {L : ℕ} {B : ℝ} (hf : Frm s P Q a β u v) (hP : P.ok) (hc : Cur s X) (hX : P.good X) (hd : OutS s X d) (hfar : Far (5 * a) d)
    (hb : d.bounded L B) (hA : Aft d Q.E c t ℓ) (h : One s Q β X d c t ℓ κ y₁ y₀ u₁ e)
    (hk : Cuts s (c.zipChart t) (slit c t) κ y₁ y₀ u₁ τ k b g) : Poks L B (d.after c t) (pk k b g (nr g)) u v := by
  refine hk.poks (outS_cht hc hd) rfl (fun i r hr => ?_) (fun r hr => hf.v1 _ (h.inC r hr)) (fun i j y hy _ => ?_) (one_mrks hf hc hd hfar hA h hk)
    hA.good hA.legal (N11_3Fin.after_lengths hd.legal.1 hb hA.use.good hA.use.word t) (ends_after hc hd hA)
  · rw [h.val i r hr]
    exact hf.u1 i _ ⟨mul_nonneg (h.mem i).1.le hr.1, by nlinarith [(h.mem i).1, (h.mem i).2, hr.1, hr.2]⟩
  · rcases side_or s j with rfl | rfl
    · have h6 : d.f (realPt y) ∈ j.physicalRay := hd.ray ▸ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact hf.vw _ (N14_1FinTrcFwd.ray_pt h6).2.2
    · have h6 : d.f (realPt y) ∈ X.openTrace := hd.crv ▸ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact hf.vcrv hP hX (N14_1FinTrcFwd.open_sub X h6)

end IGBlueprint.Lib.N14_1FinTrc
