import IGBlueprint.Lib.N50_2FinNpc
import IGBlueprint.Lib.N50_2FinGbi
import IGBlueprint.Lib.N63_2FinWal

/-!
# Node 50.2, `InnerStep`: the lift of an inner cell

`far_pair`: the contacts of a code are in the order of the walk. `inner_lift`: the lift of the secants of an inner cell, normalized by the lifted walks, is the
lift of the code of 47.2 plus the lift of the common disk. No multiple of the period is left.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N47_2FinLaw (br ar0 Path01 cl_iff isOpen_H convex_H Rel Cod path01_of)

variable {d : Host} {F : SphereMap} {C T : Chamber} {Z : BankPair} {n : ℕ} {e : Cod}

/-- The contacts of a code are in the order of the walk. -/
theorem far_pair {K : ℝ} {p : Word × ℝ} {B : BankPair} (hB : ∀ s, (B s).Simple ∧ halfChord (B s)) (h : Rel K p (B .left) (B .right) n e) (s : Side)
    {x y t t' : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.ray) (h0 : 0 ≤ t) (htt : t < t') (ht1 : t' < 1) (e1 : wk B s t = e.f x) (e2 : wk B s t' = e.f y) :
    |x| < |y| := by
  have hBs : s.select (B .left) (B .right) = B s := by cases s <;> rfl
  have ht : t ∈ Ico (0 : ℝ) 1 := ⟨h0, htt.trans ht1⟩
  have ht' : t' ∈ Ico (0 : ℝ) 1 := ⟨h0.trans htt.le, ht1⟩
  have hft : ∀ {r : ℝ}, r ∈ Ico (0 : ℝ) 1 → ∀ {x : ℝ}, wk B s r = e.f x → (B s).firstTime {pt (e.f x)} = r := fun {r} hr {x} e => by
    rw [← e, show pt (wk B s r) = _ from N47_2FinLaw.pt_vl (hB s).1 (hB s).2 hr]; exact N15_1.firstTime_run (hB s).1 (Ico_subset_Icc_self hr)
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with h1 | h1
  · have h2 := h.geom.times (hB .left).1 (hB .right).1 s (le_of_lt hy) (le_of_lt hx) h1
    rw [hBs, hft ht e1, hft ht' e2] at h2
    exact absurd h2 (not_lt.2 htt.le)
  · have h2 : x = y := by
      rcases abs_eq_abs.1 h1 with h3 | h3
      · exact h3.symm
      · have a1 : 0 < s.sign * x := hx
        have a2 : 0 < s.sign * y := hy
        rw [h3] at a2
        linarith
    rw [h2] at e1
    exact htt.ne ((path01_of (hB s).1 (hB s).2).1.inj ht ht' (e1.trans e2.symm))

/-- The sides of the closing chord are simple chords. -/
theorem bnk_chord (hf : Fct d.K (depth d) (field d)) (s : Side) : (bnk d s).Simple ∧ halfChord (bnk d s) := by
  have ho : frontierOrder (bnk d .left) (bnk d .right) ((closing d).map exchange) := hf.pre.band
  cases s
  · exact ⟨ho.1, ho.2.2.1⟩
  · exact ⟨ho.2.1, ho.2.2.2.1⟩

/-- The chart of an inner cell in the coordinates of the common disk. -/
theorem inner_loc (he : Cde d n e) {z : ℂ} (hz : z ∈ closure H) : localCoord (F ∘ exchange ∘ e.sp) z = Rch F (e.f z) := by
  show value (F (exchange (e.sp (pt z)))) = value (F (exchange (pt (e.f z))))
  rw [he.2.val z hz]

theorem ef_cl (he : Cde d n e) {z : ℂ} (hz : z ∈ closure H) : e.f z ∈ closure H :=
  cl_iff.2 (he.2.geom.gim hz)

/-- The clock of a side of the closing chord on the lifted side. -/
theorem bnk_sh (hF : Fra d F C) (hZ : BandEq d F C Z) (hf : Fct d.K (depth d) (field d)) (s : Side) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1)
    (hb : wk Z s t = Rch F 0) : ∃ σ, Sh (bnk d s) (Z s) (F ∘ exchange) σ ∧ σ 0 = t := by
  obtain ⟨hB, hc⟩ := bnk_chord hf s
  obtain ⟨a1, a2⟩ := band_arc hZ s
  have hst := hF.strip'
  have hsub : (bnk d s).trace ⊆ closure half := hc.2.2
  obtain ⟨Φ, -, htr⟩ := hZ.tr
  have hcont : ContinuousOn (F ∘ exchange) (bnk d s).trace := hst.1.1.2.mono hsub
  obtain ⟨σ, hσ⟩ := exists_sh hB a1.simple hcont (hst.2.mono hsub) (fun x hx => by
      rw [htr s, N19_2.trace_map_eq hsub hst.1.1.2]; exact Or.inl ⟨x, hx, rfl⟩) (by
      have h1 : (bnk d s).run 1 = pole := hc.2.1
      have h2 : (Z s).run 1 = pole := a2
      rw [h1, h2, hst.1.2.2, hF.enter])
  refine ⟨σ, hσ, a1.simple (hσ.mem 0 ⟨le_rfl, zero_le_one⟩) (Ico_subset_Icc_self ht) ?_⟩
  have h0 : (bnk d s).run 0 = pt 0 := hc.1
  rw [hσ.run 0 ⟨le_rfl, zero_le_one⟩, h0, ← (a1.val ht).1]
  show _ = pt (wk Z s t)
  rw [hb, hF.val zero_cl]

/-- **The lift of an inner cell.** -/
theorem inner_lift (hF : Fra d F C) (hZ : BandEq d F C Z) (hf : Fct d.K (depth d) (field d)) (he : Cde d n e) {t : Side → ℝ} {ρ τ : ℂ → ℂ → ℝ}
    (hC : Ctr (fun s => wk Z s) t (Rch F)) (hρ : Crd (fun s => wk Z s) t (Rch F) ρ) (hτ : Grd Z (F ∘ exchange ∘ e.sp) τ) :
    ∀ z ∈ closure H, ∀ w ∈ closure H, z ≠ w → τ z w = e.tn z w + ρ (e.f z) (e.f w) := by
  have hG := he.2.geom
  have hP : PairLift (closure H) (localCoord (F ∘ exchange ∘ e.sp)) fun z w => e.tn z w + ρ (e.f z) (e.f w) :=
    N63_2Fin.pairLift_congr (N27_3Fin.pairLift_comp he.2.pairLift hG.gcont hρ.pair fun z hz => ef_cl he hz) fun z hz => (inner_loc he hz).symm
  obtain ⟨m, hm⟩ := pair_int subset_closure Subset.rfl hτ.pair hP
  obtain ⟨s, a, a', x, y, h0, haa, ha1, hx, hy, ex, ey, hpin⟩ := rel_pin (bnk_chord hf) he.2
  have hxy := far_pair (bnk_chord hf) he.2 s hx hy h0 haa ha1 ex ey
  have hne : (x : ℂ) ≠ y := fun e => by rw [Complex.ofReal_injective e] at hxy; exact lt_irrefl _ hxy
  obtain ⟨σ, hσ, h2⟩ := bnk_sh hF hZ hf s (hC.time s) (hC.beg s)
  obtain ⟨p1, p2, -, -⟩ := path01_of (bnk_chord hf s).1 (bnk_chord hf s).2
  have p1 : Path01 (wk (bnk d) s) := p1
  have p2 : wk (bnk d) s 0 = 0 := p2
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hσI : MapsTo σ (Ico 0 1) (Ico 0 1) := fun r hr =>
    ⟨(hσ.mem r (Ico_subset_Icc_self hr)).1, (hσ.mono (Ico_subset_Icc_self hr) i1 hr.2).trans_le (hσ.mem 1 i1).2⟩
  have hr : ∀ r ∈ Ico (0:ℝ) 1, wk Z s (σ r) = Rch F (wk (bnk d) s r) := fun r hr => by
    show value ((Z s).run (σ r)) = value ((F ∘ exchange) (pt (wk (bnk d) s r)))
    rw [hσ.run r (Ico_subset_Icc_self hr), show pt (wk (bnk d) s r) = _ from N47_2FinLaw.pt_vl (bnk_chord hf s).1 (bnk_chord hf s).2 hr]
  have ha : a ∈ Ico (0:ℝ) 1 := ⟨h0, haa.trans ha1⟩
  have ha' : a' ∈ Ico (0:ℝ) 1 := ⟨h0.trans haa.le, ha1⟩
  have k1 := br_sh hC hρ s p1 p2 (hσ.cont.mono Ico_subset_Icc_self) (hσ.mono.mono Ico_subset_Icc_self) hσI h2 hr h0 haa ha1
  have f1 : wk Z s (σ a) = localCoord (F ∘ exchange ∘ e.sp) x := by rw [hr a ha, ex, inner_loc he (real_cl' x)]
  have f2 : wk Z s (σ a') = localCoord (F ∘ exchange ∘ e.sp) y := by rw [hr a' ha', ey, inner_loc he (real_cl' y)]
  have k2 := hτ.arg s x (le_of_lt hx) (σ a) (hσI ha) f1 y (real_cl' y) hne.symm fun r hr' => by
    rw [← f2]
    exact (hC.path s).ne (hσ.mono (Ico_subset_Icc_self ha) (Ico_subset_Icc_self ha') haa) (hσI ha').2 (hσI ha).1 r hr'
  rw [← f2, k1, hpin, ex, ey, N47_2FinLaw.ar0_side s hx hy hxy] at k2
  have k3 := hm x (real_cl' x) y (real_cl' y) hne
  have k4 : (m : ℝ) * (2 * π) = 0 := by linarith
  intro z hz w hw hzw
  rw [hm z hz w hw hzw, k4, add_zero]

end IGBlueprint.Lib.N50_2Fin
