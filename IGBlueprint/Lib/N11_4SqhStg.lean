import IGBlueprint.Lib.N11_4SqhAsm
import IGBlueprint.Lib.N11_4SdmPce
import IGBlueprint.Lib.N11_4ShfStg
import IGBlueprint.Lib.N72_7FinFflTip

/-! # Node 11.4, the middle of a walk: the line after a part of a path

`Stg w P Z u`: `P` is the trace of a part of a path in the half plane with the word `w`, `Z` the chart of what is left, `u` the word on its line. `stg_id`: no path at all.
`stg_of`: a stage of a simple path. -/

set_option autoImplicit false
open Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw

structure Stg (w : Word) (P : Set Sph) (Z : SphereMap) (u : Word) : Prop where
  ext : Extended Z half (Z '' half)
  up : Z '' half ⊆ half \ P
  tip : Z (pt 0) ∈ P
  tip1 : ∀ p ∈ closure half, Z p = Z (pt 0) → p = pt 0
  top : Z pole = pole
  top1 : ∀ p ∈ closure half, Z p = pole → p = pole
  clos : IsClosed P
  sub : P ⊆ closure half
  thin : ∀ x y : ℝ, x < y → ∃ z ∈ Icc x y, realPt z ∉ P
  absorb : ∀ A : Set Sph, IsPreconnected A → A ⊆ half \ P → (A ∩ Z '' half).Nonempty → A ⊆ Z '' half
  word : u.ordered
  old : w.ordered
  zero : ∀ s : Side, ∀ v ∈ s.ray, Z (realPt v) ∈ half → u.cum s |v| = 0
  rd : ∀ s : Side, ∀ v ∈ s.ray, Z (realPt v) ∉ P → ∃ y ∈ s.ray, Z (realPt v) = realPt y ∧ u.cum s |v| = w.cum s |y| ∧ (y ∈ w.marks → v ∈ u.marks) ∧
    ∀ Q : Sph → Prop, (∀ᶠ v' in 𝓝 v, Q (Z (realPt v'))) → ∀ᶠ y' in 𝓝 y, Q (realPt y')
  mark : ∀ v ∈ u.marks, Z (realPt v) ∉ P → ∃ y ∈ w.marks, Z (realPt v) = realPt y

theorem ray_or {v : ℝ} (h : v ≠ 0) : ∃ s : Side, v ∈ s.ray := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨.left, by show 0 < (-1 : ℝ) * v; linarith⟩
  · exact ⟨.right, by show 0 < (1 : ℝ) * v; linarith⟩

theorem ray_ne {s : Side} {v : ℝ} (h : v ∈ s.ray) : v ≠ 0 := by
  rintro rfl; exact absurd (show 0 < s.sign * 0 from h) (by simp)

theorem half_ext : Extended id half (id '' half) := by
  rw [image_id]
  have h := (N7_3Fin.Emb.aff one_pos 0)
  exact ⟨⟨N1_2.isRegion_half, N1_2.isRegion_half, bijOn_id _, continuousOn_id, fun z _ _ => by
    have : localCoord (id : SphereMap) = id := by funext z; rfl
    rw [this]; exact differentiableAt_id⟩, continuousOn_id⟩

/-- No path at all. -/
theorem stg_id {w : Word} (hw : w.ordered) : Stg w {pt 0} id w where
  ext := half_ext
  up := by rw [image_id]; exact fun p hp => ⟨hp, fun h => N7_3Fin.realPt_not_half 0 (by rw [← zero_real, ← mem_singleton_iff.1 h]; exact hp)⟩
  tip := rfl
  tip1 := fun _ _ h => h
  top := rfl
  top1 := fun _ _ h => h
  clos := isClosed_singleton
  sub := by rintro _ rfl; exact N11_4.zero_mem_closure_half
  thin := fun x y h => by
    by_cases h0 : x = 0
    · exact ⟨y, ⟨h.le, le_rfl⟩, fun k => by
        have := rp_inj ((mem_singleton_iff.1 k).trans zero_real); linarith⟩
    · exact ⟨x, ⟨le_rfl, h.le⟩, fun k => h0 (rp_inj ((mem_singleton_iff.1 k).trans zero_real))⟩
  absorb := fun A _ h _ => by rw [image_id]; exact fun p hp => (h hp).1
  word := hw
  old := hw
  zero := fun s v _ h => absurd h (N7_3Fin.realPt_not_half v)
  rd := fun s v hv _ => ⟨v, hv, rfl, rfl, fun h => h, fun _ h => h⟩
  mark := fun v hv _ => ⟨v, hv, rfl⟩

variable {w : Word} {a : Stage} {t : ℝ≥0}

/-- What is left is `free` of the path. -/
theorem free_of (ha : N11_1FinDefs.Fine w a) (h0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) : a.zipChart t '' half = N11_4Sqc.free (a.η '' Icc 0 t) := by
  obtain ⟨b, hb, hW, -, hZ, -, -⟩ := exists_long ha h0 ht
  have hbt : (t : ℝ≥0∞) < b.life := by rw [hb.good.2.1]; exact ENNReal.coe_lt_top
  obtain ⟨-, -, -, -, hZim, -⟩ := N10_7Fin.zp_stage (a := b) ⟨hb.good.1, hb.good.2.2.1.1, hb.good.2.2.2⟩ h0 hbt
  have e : b.toDrive.realDriver = a.toDrive.realDriver := by unfold Drive.realDriver; funext s; show b.W _ = a.W _; rw [hW]
  rw [← hZ, hZim, e]
  unfold N11_4Sqc.free
  rw [← N11_4Sqc.hull_eq_fill ha ht]; rfl

theorem stg_of (hw : w.ordered) (ha : N11_1FinDefs.Fine w a) (hr : N42_1Fin.Reg w a) (h0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (hs : (a.segment t).Simple) :
    Stg w (a.segment t).trace (a.zipChart t) (a.reword w t) := by
  have G := hr.geo h0 ht
  have N := N11_4Sqc.nice_of_fine ha h0 ht hs
  obtain ⟨W, -, hd, hc, -, -, hre, ho⟩ := hr.alive h0 ht
  obtain ⟨S, Ω, hcut, e1, e2⟩ := cut_data ha h0 ht
  have hext : Extended (a.zipChart t) half (a.zipChart t '' half) := by
    obtain ⟨b, hb, -, -, hZ, -, -⟩ := exists_long ha h0 ht
    obtain ⟨U, -, hU, -⟩ := StrongMarkov.zipChart_chord hb.good.2.2.1 hb.good.2.2.2 hb.good.1 hb.good.2.1 h0
    rw [hZ] at hU
    rwa [hU.1.2.2.1.image_eq]
  have hf : (a.segment t).finish = pt (a.η t) := by
    obtain ⟨φ, hφ⟩ := N11_4Sqc.exists_clk (t := t) ha
    refine hφ.ends.2.trans ?_
    show pt (a.η ((t : ℝ) * 1).toNNReal) = _
    rw [mul_one, Real.toNNReal_coe]
  refine ⟨hext, ?_, ?_, ?_, G.inf, ?_, trace_cl _, G.sub, N11_4Shf.thin_nice N, ?_, ho hw, hw, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact G.up hp
  · rw [G.tip]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  · intro p hp e
    have hfin : a.zipChart t (pt 0) ∈ (a.segment t).trace := by rw [G.tip]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rcases N7_3Fin.closed_cases hp with h | rfl | ⟨x, rfl⟩
    · exact absurd (e ▸ hfin) (G.up h).2
    · rw [G.inf] at e; exact absurd (e ▸ hfin) G.fin
    · have hx : ((x : ℝ) : ℂ) ∈ QuantumZipper.Hbar := by show (0 : ℝ) ≤ ((x : ℝ) : ℂ).im; simp
      have h1 := N72_7Fin.Fot.Tu.Ffl.tip_only hr h0 ht hx (OnePoint.coe_injective ((N27_4Fin.pt_zip G hx).trans (e.trans (G.tip.trans hf))))
      show pt ((x : ℝ) : ℂ) = pt 0
      rw [h1]
  · intro p hp e
    rcases N7_3Fin.closed_cases hp with h | h | ⟨x, rfl⟩
    · exact absurd (e ▸ (G.up h).1) N14_1FinTrcFwd.pole_not
    · exact h
    · exfalso
      by_cases x0 : x = 0
      · subst x0; rw [← zero_real, G.tip] at e
        exact G.fin (e ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
      · obtain ⟨s, hs⟩ := ray_or x0
        rcases G.bd s x hs with h | ⟨y, -, h⟩
        · exact G.fin (e ▸ h)
        · exact OnePoint.coe_ne_infty _ (h.symm.trans e)
  · intro A hA hAs hAm
    obtain ⟨C, hC, rfl⟩ := N11_4Sqc.lift_half (hAs.trans sdiff_subset)
    rw [e2] at hAm ⊢
    refine image_mono (hcut.absorb (N11_4Sqc.conn_pt.1 hA) (fun z hz => ⟨hC hz, fun h => (hAs ⟨z, hz, rfl⟩).2 (e1 ▸ ⟨z, h, rfl⟩)⟩) ?_)
    obtain ⟨_, ⟨z, hz, rfl⟩, z', hz', e⟩ := hAm
    exact ⟨z, hz, OnePoint.coe_injective e ▸ hz'⟩
  · exact fun s v hv h => (N11_4Ssn.reads2 hw hr h0 ht s hv).2 h
  · exact fun s v hv h => N11_4Ssn.free hw hr h0 ht hv h
  · intro v hv h
    by_cases v0 : v = 0
    · subst v0; exact absurd ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [← zero_real, G.tip]; rfl⟩ h
    · obtain ⟨s, m, hm, e⟩ := (N11_4Sqa.mem_marks'.1 hv).resolve_left v0
      rw [hre, N7_3Fin.atSide_pushed] at hm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      have hsv : v ∈ s.ray := by
        have h1 := ((N11_4Sqa.ordered_iff _).1 (ho hw) s).2 _ (by rw [hre, N7_3Fin.atSide_pushed]; exact hm)
        have h2 : 0 ≤ s.sign * v := e ▸ h1
        refine lt_of_le_of_ne h2 fun h3 => v0 ?_
        have := N11_4Sqa.sg_back s v
        rw [← this, ← h3, mul_zero]
      obtain ⟨y, hy, ey, hal, him⟩ := (hc s v hsv).resolve_left h
      have : p.1 = y := N42_1Fin.eq_of_loc hd hy hal (by rw [him]; exact e)
      exact ⟨y, N11_4Sqa.mem_marks'.2 (.inr ⟨s, p, hp, this⟩), ey⟩

end IGBlueprint.Lib.N11_4Sqh
