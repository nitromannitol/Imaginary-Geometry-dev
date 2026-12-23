import IGBlueprint.Lib.N72_8FinHeldDefs
import IGBlueprint.Lib.N72_8FinHelGo
import IGBlueprint.Lib.N72_7FinAbvAsm
import IGBlueprint.Lib.N72_7FinGeo
import IGBlueprint.Lib.N72_8FinNar
import IGBlueprint.Lib.N72_8FinRidAsm

/-!
# Node 72.8: `InnerStep'` and `SeamStep'` from their parts

`before_cases`: before the seam a bank is on the image of the closed half-plane (not random). `innerStep'_of`: from G1, `InnerOpen`, `LandRid`, `CopyRid`, `LandReal`.
`seamStep'_of`: from G1, `FootRid`, `StartRid`, `CritReal`: the foot, and above the critical weight the start of the lap, are over the open disc, so they are not real points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good)
open IGBlueprint.Lib.N72_5Fin (Facts)
open IGBlueprint.Lib.N72_7Fin (Cur seam bank_ends lap_old old_ne start_join join_time start_time start_disc cone_pole one_disc cone_real map_tr)
open IGBlueprint.Lib.N62_8Fin (Sample)

variable {C : Set Sample} {p : ConeProfile} {S S' : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {s : Side} {t c : ℝ}

/-- **The first part of each bank is the wall of the disk.** (The right side is the proof of `N72_7Fin.foot_time`.) -/
theorem wall_part (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (s : Side) :
    ∃ t ∈ Ioo (0 : ℝ) 1, (banks p x s).run t = seam d s ∧ (banks p x s).part 0 t = (d.walls s).map d.embed := by
  cases s with
  | left => exact start_time hg hp hs hd
  | right =>
    obtain ⟨-, -, h1, -, -, h2, -, h3, h4, -⟩ := hd.glu
    have h5 : d.remainder.start = d.lap.finish := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.1; exact h
    obtain ⟨e1, e2⟩ := bank_ends hs .right
    have hq0 := old_ne hg hd.rcd .right (lap_old hd.lap h5 h3.1)
    have hj : ((d.walls .right).map d.embed).finish = ((d.lap.between (d.embed (realPt d.foot)) d.lap.finish).join d.remainder).start := by
      have h6 : (d.lap.between (d.embed (realPt d.foot)) d.lap.finish).start = d.embed (realPt d.foot) :=
        (N60_4Fin.part_start _ _ _).trans (N47_2Fin.first_run h3.1)
      have h7 : (d.lap.between (d.embed (realPt d.foot)) d.lap.finish).finish = d.lap.finish :=
        (N60_4Fin.part_finish _ _ _).trans (N47_2Fin.first_run ⟨1, N47_2Fin.mem1, rfl⟩)
      rw [h1, start_join (h7.trans h5.symm), h6]
    obtain ⟨θ, hθ, e, e'⟩ := join_time hj (by rw [← h2, e1, h1]; exact hq0) (by
      rw [← h2, e2, h1]; intro e; rw [e, cone_pole] at h4; exact one_disc h4)
    exact ⟨θ, hθ, by rw [h2, e, h1]; rfl, by rw [h2, e']⟩

/-- **Before the seam a bank is on the image of the open half-plane or of the real line.** -/
theorem before_cases (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hc : c ∈ Ioo (0 : ℝ) 1) (e : (banks p x s).run c = seam d s)
    (ht : t ∈ Ioo (0 : ℝ) c) : (banks p x s).run t ∈ d.embed '' half ∨ ∃ y : ℝ, (banks p x s).run t = d.embed (realPt y) := by
  obtain ⟨hb, hh⟩ := bank_half hs s
  obtain ⟨θ, hθ, e1, e2⟩ := wall_part hg hp hs hd s
  obtain rfl : θ = c := hb (Ioo_subset_Icc_self hθ) (Ioo_subset_Icc_self hc) (e1.trans e.symm)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, h2, -⟩ := hd.rcd.1
  have hW : (d.walls s).trace ⊆ closure half := (hd.root.walls s).2.2.1.trans hd.root.sub
  have h3 : (banks p x s).run t ∈ d.embed '' (d.walls s).trace := by
    rw [← map_tr (h1.2.mono hW), ← e2, N15_1.trace_part _ le_rfl hc.1.le hc.2.le]
    exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  obtain ⟨z, hz, h4⟩ := h3
  rcases N7_3Fin.closed_cases (hW hz) with h | h | ⟨y, h⟩
  · exact Or.inl ⟨z, h, h4⟩
  · -- the pole goes to the source
    exact absurd (hb ⟨ht.1.le, (ht.2.trans hc.2).le⟩ ⟨le_rfl, zero_le_one⟩ (h4.symm.trans ((congrArg d.embed h).trans (h2.trans hh.1.symm)))) ht.1.ne'
  · exact Or.inr ⟨y, by rw [← h4, h]⟩

/-- A point over the open disc which is not the source is not a real point. -/
theorem not_real {z : Sph} (h : coneProjection z ∈ disc) (h0 : z ≠ pt 0) (y : ℝ) : z ≠ realPt y := by
  rintro rfl
  exact cone_real (fun h1 => h0 (by rw [h1]; exact congrArg pt Complex.ofReal_zero)) h

/-- A current disk for more tests. -/
theorem Cur.of_facts (h : Facts p S' x) (hd : Cur p S x d) : Cur p S' x d :=
  ⟨hd.rcd, N72_5Fin.old_lap N72_5Fin.lapStep N72_5Fin.tailStep h hd.rcd, hd.glu, hd.root⟩

theorem facts_all (h42 : N72_2Fin.Open42_2L) (hp : Fit p) (hS : Full (dual p.K) S) :
    ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → Facts p S x :=
  N72_5Fin.facts_ae N72_5Fin.tipStep (N72_5Fin.nullStep h42) (N72_5Fin.walkStep h42) hp hS

/-- **`InnerStep'`** from its parts. -/
theorem innerStep'_of (h42 : N72_2Fin.Open42_2L) (g1 : RidOfSeen) (b0 : InnerOpen) (b1 : LandRid) (b3 : CopyRid) (b4 : LandReal) : InnerStep' := by
  intro p hp C hC S hS
  obtain ⟨S₁, hS₁, hR⟩ := g1 p hp.1 C hC
  have h2 := full_inter hS hS₁
  have hcopy : ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d →
      p.c = crit p.K → ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x .left).run c = d.lap.start → ∀ t ∈ Ioo (0 : ℝ) c, ∀ y ∈ Icc 0 (1 + d.foot),
        (banks p x .left).run t = d.embed (realPt y) → Rid C p x .left (banks p x .left) t := by
    by_cases h : p.c = crit p.K
    · filter_upwards [b3 p hp h C hC S hS] with x a hf hs d hd _ using a hf hs d hd
    · exact ae_of_all _ fun x _ _ _ _ h' => absurd h' h
  filter_upwards [facts_all h42 hp h2, b0 p hp _ h2, b1 p hp C hC S hS, hcopy, b4 p hp S hS] with x a0 a1 a2 a3 a4 hf hs d hd s c hc e t ht
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hc.2⟩
  rcases before_cases (a0 hf).good hp hs hd hc e ht with h | ⟨y, h⟩
  · have h1 := a1 hf hs d (Cur.of_facts (a0 hf) hd) s c hc e t ht h
    exact ⟨hR x s _ (bank_half hs s).1 t ht1 ((SeenP.of_seen h1).mono fun _ _ => inter_subset_right), fun _ _ => (SeenP.of_seen h1).mono fun _ _ => inter_subset_left⟩
  · refine ⟨?_, fun z hz => a4 hf hs d hd s c hc e t ht y z h hz⟩
    by_cases h3 : p.c = crit p.K ∧ s = .left ∧ y ∈ Icc 0 (1 + d.foot)
    · obtain ⟨h4, rfl, h5⟩ := h3
      exact a3 hf hs d hd h4 c hc e t ht y h5 h
    · exact a2 hf hs d hd s c hc e t ht y h h3

/-- **`SeamStep'`** from its parts. -/
theorem seamStep'_of (h42 : N72_2Fin.Open42_2L) (g1 : RidOfSeen) (b1 : StartRid) (b2 : FootRid) (b3 : CritReal) : SeamStep' := by
  intro p hp C hC S hS
  obtain ⟨S₁, hS₁, hR⟩ := g1 p hp.1 C hC
  have h2 := full_inter hS hS₁
  have hL : ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d →
      ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start → Kept C p S x .left (banks p x .left) t := by
    rcases (N72_3Fin.crit_le hp).lt_or_eq with h | h
    · filter_upwards [facts_all h42 hp hS, b1 p hp h C hC S hS] with x a0 a hf hs d hd t ht e
      obtain ⟨hb, hh⟩ := bank_half hs .left
      refine ⟨a hf hs d hd t ht e, fun y hy => absurd hy (not_real ?_ ?_ y)⟩
      · rw [e]; exact start_disc (a0 hf).good hd h
      · exact fun h0 => ht.1.ne' (hb (Ioo_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩ (h0.trans hh.1.symm))
    · filter_upwards [facts_all h42 hp h2, b3 p hp h.symm _ h2] with x a0 a hf hs d hd t ht e
      have h1 := a hf hs d (Cur.of_facts (a0 hf) hd) t ht e
      exact ⟨hR x .left _ (bank_half hs .left).1 t ht (h1.mono fun _ _ => inter_subset_right), fun _ _ => h1.mono fun _ _ => inter_subset_left⟩
  filter_upwards [hL, b2 p hp C hC S hS] with x a b hf hs d hd s t ht e
  cases s with
  | left => exact a hf hs d hd t ht e
  | right =>
    obtain ⟨hb, hh⟩ := bank_half hs .right
    refine ⟨b hf hs d hd t ht e, fun y hy => absurd hy (not_real ?_ ?_ y)⟩
    · rw [e]; obtain ⟨-, -, -, -, -, -, -, -, h4, -⟩ := hd.glu; exact h4
    · exact fun h0 => ht.1.ne' (hb (Ioo_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩ (h0.trans hh.1.symm))

end IGBlueprint.Lib.N72_8Fin
