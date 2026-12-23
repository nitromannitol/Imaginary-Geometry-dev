import IGBlueprint.Lib.N63_1FinCvd
import IGBlueprint.Lib.N63_1FinSbc
import IGBlueprint.Lib.N27_5SitesRuns
import IGBlueprint.Lib.N79_1SubarcKit

/-!
# Node 79.1, second line: a piece of a piece

`window_step`: a path without pauses whose window is a piece of a curve `R` runs, near each inner time, along any given piece of `R` about the point of that time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1Fse

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (exists_clocked Clocked)
open IGBlueprint.Lib.N47_2Fin (part_of)
open IGBlueprint.Lib.N60_4Fin (run_cont)

/-- A part of a curve is a piece of every longer part. -/
theorem part_sub (c : Curve) {x y y' x' : ℝ} (h1 : x ≤ y) (h2 : y ≤ y') (h3 : y' ≤ x') : (c.part y y').subarc (c.part x x') := by
  rcases h1.eq_or_lt with rfl | h1'
  · rcases (h2.trans h3).eq_or_lt with h | h
    · have e : y' = x := le_antisymm (h3.trans h.symm.le) h2
      subst e; subst h
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, by
        have := (N47_2Fin.part_of (d := c.part y' y') (G := fun s => (c.part y' y').run s) (σ := id) zero_le_one continuousOn_id
          (monotone_id.monotoneOn _) fun _ _ => rfl)
        simp only [id] at this
        rw [this]
        simpa using N62_7Fin.ofFun_run (c.part y' y')⟩
    · exact aux h le_rfl h2 h3
  · exact aux (h1'.trans_le (h2.trans h3)) h1 h2 h3
where
  aux {x y y' x' : ℝ} (h : x < x') (h1 : x ≤ y) (h2 : y ≤ y') (h3 : y' ≤ x') : (c.part y y').subarc (c.part x x') := by
    have hd : 0 < x' - x := sub_pos.2 h
    have hF : ContinuousOn (fun s => c.run (x + (x' - x) * s)) unitInterval := ((run_cont c).comp (by fun_prop)).continuousOn
    have := N79_1SubarcKit.ofFun_window_subarc hF (α := (y - x) / (x' - x)) (β := (y' - x) / (x' - x)) (div_nonneg (by linarith) hd.le)
      (div_le_div_of_nonneg_right (by linarith) hd.le) ((div_le_one hd).2 (by linarith))
    have e : (Curve.ofFun fun u => c.run (x + (x' - x) * ((y - x) / (x' - x) + ((y' - x) / (x' - x) - (y - x) / (x' - x)) * u))) = c.part y y' := by
      unfold Curve.part
      congr 1; funext u; congr 1; field_simp; ring
    rw [e] at this
    exact this

/-- The run of a nontrivial curve has no pauses. -/
theorem run_moves {c : Curve} (hc : c.Nontrivial) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ s ∈ Icc a b, c.run s ≠ c.run a := by
  have ha' : a ∈ unitInterval := ⟨ha, hab.le.trans hb⟩
  have hb' : b ∈ unitInterval := ⟨ha.trans hab.le, hb⟩
  obtain ⟨x, hx, hne⟩ := N27_5.rep_no_constant hc ⟨a, ha'⟩ ⟨b, hb'⟩ hab
  refine ⟨x, ⟨hx.1, hx.2⟩, ?_⟩
  rw [N1_1.run_mk c x.2, N1_1.run_mk c ha']
  exact hne

theorem window_step {G : ℝ → Sph} (hG : ContinuousOn G (Icc 0 1)) (hn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, G c ≠ G a) {R : Curve}
    (h : (Curve.ofFun G).subarc R) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ p ∈ Ioo (0 : ℝ) 1, R.run p = G t ∧ ∀ u v : ℝ, 0 ≤ u → u < p → p < v → v ≤ 1 → ∀ e : ℝ, 0 < e →
      ∃ a b : ℝ, 0 ≤ a ∧ t - e < a ∧ a < t ∧ t < b ∧ b < t + e ∧ b ≤ 1 ∧ (Curve.ofFun fun s => G (a + (b - a) * s)).subarc (R.part u v) := by
  obtain ⟨a0, ha0, b0, hb0, hR⟩ := h
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  obtain ⟨φ, hφ⟩ := exists_clocked hG
  have hφs := hφ.strict hn
  -- the curve `R` moves and its window is not a point
  obtain ⟨c0, hc0, hne⟩ := hn 0 1 le_rfl zero_lt_one le_rfl
  have hval : ∀ s ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) 1, R.run (a0 + (b0 - a0) * x) = G s := fun s hs => by
    have h1 : (Curve.ofFun G).run (φ s) ∈ (R.part a0 b0).trace := hR ▸ ⟨φ s, hφ.maps hs, rfl⟩
    obtain ⟨ψ, hψ⟩ := exists_clocked (F := fun s => R.run (a0 + (b0 - a0) * s)) ((run_cont R).comp (by fun_prop)).continuousOn
    rw [show R.part a0 b0 = Curve.ofFun fun s => R.run (a0 + (b0 - a0) * s) from rfl, hψ.trace] at h1
    obtain ⟨x, hx, e⟩ := h1
    exact ⟨x, hx, e.trans (hφ.run s hs)⟩
  have hab : a0 < b0 := by
    refine lt_of_le_of_ne hb0.1 fun e => hne ?_
    obtain ⟨x, -, hx⟩ := hval c0 hc0
    obtain ⟨y, -, hy⟩ := hval 0 h01
    rw [← hx, ← hy, e]; simp
  have hin : ∀ x ∈ Icc (0 : ℝ) 1, a0 + (b0 - a0) * x ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by nlinarith [ha0.1, hx.1], by nlinarith [hb0.2, hx.2]⟩
  have hRn : R.Nontrivial := by
    obtain ⟨x, hx, hx'⟩ := hval c0 hc0
    obtain ⟨y, hy, hy'⟩ := hval 0 h01
    exact ⟨_, ⟨_, hin x hx, rfl⟩, _, ⟨_, hin y hy, rfl⟩, by rw [hx', hy']; exact hne⟩
  -- the clock of the window of `R`
  obtain ⟨κ, hκ⟩ := exists_clocked (F := fun s => R.run (a0 + (b0 - a0) * s)) ((run_cont R).comp (by fun_prop)).continuousOn
  have hκs := hκ.strict fun a b ha hab' hb => by
    obtain ⟨s, hs, hs'⟩ := run_moves hRn (hin a ⟨ha, hab'.le.trans hb⟩).1 (show a0 + (b0 - a0) * a < a0 + (b0 - a0) * b by nlinarith) (hin b ⟨ha.trans hab'.le, hb⟩).2
    have hd : 0 < b0 - a0 := sub_pos.2 hab
    refine ⟨(s - a0) / (b0 - a0), ⟨(le_div_iff₀ hd).2 (by linarith [hs.1]), (div_le_iff₀ hd).2 (by linarith [hs.2])⟩, ?_⟩
    show R.run (a0 + (b0 - a0) * ((s - a0) / (b0 - a0))) ≠ _
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]; exact hs'
  have hκr : ∀ s ∈ Icc (0 : ℝ) 1, (Curve.ofFun G).run (κ s) = R.run (a0 + (b0 - a0) * s) := fun s hs => hR ▸ hκ.run s hs
  have hφt : φ t ∈ Ioo (0 : ℝ) 1 := by
    have h1 := hφs h01 ht' ht.1
    have h2 := hφs ht' h11 ht.2
    rw [hφ.zero] at h1; rw [hφ.one] at h2; exact ⟨h1, h2⟩
  obtain ⟨u0, hu0, hu0'⟩ := hκ.surj ⟨hφt.1.le, hφt.2.le⟩
  have hu01 : u0 ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hu0.1 fun e => ?_, lt_of_le_of_ne hu0.2 fun e => ?_⟩
    · rw [← e, hκ.zero] at hu0'; exact hφt.1.ne hu0'
    · rw [e, hκ.one] at hu0'; exact hφt.2.ne' hu0'
  have hd : 0 < b0 - a0 := sub_pos.2 hab
  refine ⟨a0 + (b0 - a0) * u0, ⟨by nlinarith [ha0.1, hu01.1], by nlinarith [hb0.2, hu01.2]⟩, ?_, fun u v hu hup hpv hv e he => ?_⟩
  · rw [← hκr u0 hu0, hu0', hφ.run t ht']
  -- a window of the curve about the point
  set x := max 0 ((u - a0) / (b0 - a0)) with hx
  set y := min 1 ((v - a0) / (b0 - a0)) with hy
  have hxu : x < u0 := max_lt hu01.1 ((div_lt_iff₀ hd).2 (by linarith))
  have huy : u0 < y := lt_min hu01.2 ((lt_div_iff₀ hd).2 (by linarith))
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, (hxu.trans hu01.2).le⟩
  have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨(hu01.1.trans huy).le, min_le_left _ _⟩
  have hxu' : u ≤ a0 + (b0 - a0) * x := by
    have := (div_le_iff₀ hd).1 (le_max_right 0 ((u - a0) / (b0 - a0))); rw [← hx] at this; linarith
  have hyv' : a0 + (b0 - a0) * y ≤ v := by
    have := (le_div_iff₀ hd).1 (min_le_right 1 ((v - a0) / (b0 - a0))); rw [← hy] at this; linarith
  have k1 : κ x < φ t := hu0' ▸ hκs hxI hu0 hxu
  have k2 : φ t < κ y := hu0' ▸ hκs hu0 hyI huy
  have hc : ContinuousAt φ t := hφ.cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 ((hc.eventually (Ioo_mem_nhds k1 k2)).and (Ioo_mem_nhds ht.1 ht.2))
  set m := min δ e / 2 with hm
  have hm0 : 0 < m := half_pos (lt_min hδ he)
  have hmδ : m < δ := by have := min_le_left δ e; have := lt_min hδ he; rw [hm]; linarith
  have hme : m < e := by have := min_le_right δ e; have := lt_min hδ he; rw [hm]; linarith
  have q1 := hδ' (y := t - m) (by rw [Real.dist_eq]; simpa [abs_of_pos hm0] using hmδ)
  have q2 := hδ' (y := t + m) (by rw [Real.dist_eq]; simpa [abs_of_pos hm0] using hmδ)
  refine ⟨t - m, t + m, q1.2.1.le, by linarith, by linarith, by linarith, by linarith, q2.2.2.le, ?_⟩
  have hsub : Icc (t - m) (t + m) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc q1.2.1.le q2.2.2.le
  have w1 := part_of (d := Curve.ofFun G) (G := G) (σ := φ) (show t - m ≤ t + m by linarith) (hφ.cont.mono hsub) (hφ.mono.mono hsub) fun s hs => hφ.run s (hsub hs)
  have hxy : Icc x y ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hxI.1 hyI.2
  have w2 := part_of (d := Curve.ofFun G) (G := fun s => R.run (a0 + (b0 - a0) * s)) (σ := κ) (hxu.trans huy).le (hκ.cont.mono hxy) (hκ.mono.mono hxy)
    fun s hs => hκr s (hxy hs)
  have w3 : (Curve.ofFun fun s => R.run (a0 + (b0 - a0) * (x + (y - x) * s))) = R.part (a0 + (b0 - a0) * x) (a0 + (b0 - a0) * y) := by
    unfold Curve.part
    congr 1; funext s; congr 1; ring
  rw [← w1]
  refine N63_1Fin.subarc_trans (part_sub _ q1.1.1.le (hφ.mono (hsub ⟨le_rfl, by linarith⟩) (hsub ⟨by linarith, le_rfl⟩) (by linarith)) q2.1.2.le) ?_
  rw [w2, w3]
  exact part_sub _ hxu' (by nlinarith [hxu.trans huy]) hyv'

end IGBlueprint.Lib.N79_1Fse
