import IGBlueprint.Lib.N68_4FinEnd
import IGBlueprint.Lib.N48_3FinEnd
import IGBlueprint.Lib.N44_1FinTur

/-!
# Node 68.4: the winding of the past and the future, and the reversed curve

`Mz A b c`: the winding of the curve before `b` around the curve after `c`, both prolonged to the outside of the disc. `mz_rev`: for the reversed curve in the exchanged
coordinate the past and the future change their roles, so `Mz` changes its sign.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Clk)

local notation "I" => unitInterval

/-- The winding of the past of `b` around the future of `c`. -/
def Mz (A : Curve) (b c : ℝ) : ℂ := box (qx (crv A)) (-1) b (qx (crv A)) c 2

variable {P Q : ℝ → ℂ} {a b c d : ℝ}

/-- Another clock for both paths. -/
theorem box_mono {φ : ℝ → ℝ} {S : Set ℝ} (hc : ContinuousOn φ S) (hm : MonotoneOn φ S) (hab : a ≤ b) (hcd : c ≤ d) (h1 : Icc a b ⊆ S) (h2 : Icc c d ⊆ S)
    (g : Gd P (φ a) (φ b) Q (φ c) (φ d)) : Gd (fun s => P (φ s)) a b (fun s => Q (φ s)) c d ∧
      box (fun s => P (φ s)) a b (fun s => Q (φ s)) c d = box P (φ a) (φ b) Q (φ c) (φ d) := by
  have ma := h1 (left_mem_Icc.2 hab)
  have mb := h1 (right_mem_Icc.2 hab)
  have mc := h2 (left_mem_Icc.2 hcd)
  have md := h2 (right_mem_Icc.2 hcd)
  have m1 : ∀ s ∈ Icc a b, φ s ∈ Icc (φ a) (φ b) := fun s hs => ⟨hm ma (h1 hs) hs.1, hm (h1 hs) mb hs.2⟩
  have m2 : ∀ s ∈ Icc c d, φ s ∈ Icc (φ c) (φ d) := fun s hs => ⟨hm mc (h2 hs) hs.1, hm (h2 hs) md hs.2⟩
  refine ⟨⟨hab, hcd, g.cP.comp (hc.mono h1) m1, g.cQ.comp (hc.mono h2) m2,
    fun t ht => g.p0 _ (m2 t ht), fun t ht => g.p1 _ (m2 t ht), fun s hs => g.q0 _ (m1 s hs), fun s hs => g.q1 _ (m1 s hs)⟩, ?_⟩
  rw [box, box, inc_mono (γ := fun s => P s - Q (φ c)) hab (hc.mono h1) (hm.mono h1) g.n1, inc_mono (γ := fun s => P (φ b) - Q s) hcd (hc.mono h2) (hm.mono h2) g.n2,
    inc_mono (γ := fun s => P s - Q (φ d)) hab (hc.mono h1) (hm.mono h1) g.n3, inc_mono (γ := fun s => P (φ a) - Q s) hcd (hc.mono h2) (hm.mono h2) g.n4]

/-- Both paths reversed and turned by a half turn. -/
theorem box_turn {e : ℝ} (g : Gd P a b Q c d) : box (fun s => -P (e - s)) (e - b) (e - a) (fun s => -Q (e - s)) (e - d) (e - c) = box P a b Q c d := by
  have h1 := g.hab
  have h2 := g.hcd
  have key : ∀ {γ : ℝ → ℂ} {x y : ℝ}, x ≤ y → Nz γ x y → inc (fun s => -γ (e - s)) (e - y) (e - x) = -inc γ x y := by
    intro γ x y hxy hγ
    have h3 : Nz γ (e - (e - x)) (e - (e - y)) := by rwa [sub_sub_cancel, sub_sub_cancel]
    have hn : Nz (fun s => γ (e - s)) (e - y) (e - x) := ⟨hγ.1.comp (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      fun s hs => hγ.2 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
    rw [inc_neg hn (by linarith), inc_rev (by linarith) h3, sub_sub_cancel, sub_sub_cancel]
  have k1 := key h1 g.n1
  have k2 := key h2 g.n2
  have k3 := key h1 g.n3
  have k4 := key h2 g.n4
  have r : ∀ u v : ℂ, -u - -v = -(u - v) := fun u v => by ring
  simp only [box, sub_sub_cancel, r]
  rw [k1, k2, k3, k4]
  ring

/-- **The reversed curve.** -/
theorem mz_rev {A B : Curve} {e : I ≃o I} (he : ∀ t : I, B.run (e t) = exchange (A.run (1 - t))) (hA : Pth (crv A)) (hB : Pth (crv B)) {b c : ℝ}
    (rb : Reg (crv A) b) (rc : Reg (crv A) c) (hbc : b < c) {b' c' : I} (eb : (b' : ℝ) = 1 - b) (ec : (c' : ℝ) = 1 - c) (rb' : Reg (crv B) (e b')) (rc' : Reg (crv B) (e c')) :
    Mz B (e c') (e b') = -Mz A b c := by
  -- the clock on the longer interval
  set φ : ℝ → ℝ := fun t => if t ≤ 0 then t else if h : t ≤ 1 then (e ⟨cl 0 1 t, cl_mem zero_le_one t⟩ : ℝ) else t with hφ
  have e0 : e 0 = 0 := map_bot e
  have e1 : e 1 = 1 := map_top e
  have f1 : ∀ t : I, φ t = e t := fun t => by
    rcases t.2.1.eq_or_lt with h | h
    · have : t = 0 := Subtype.ext h.symm
      subst this; simp [hφ, e0]
    · have h2 : (⟨cl 0 1 t, cl_mem zero_le_one t⟩ : I) = t := Subtype.ext (cl_of t.2)
      simp only [hφ, not_le.2 h, t.2.2, ite_false, dite_true, h2]
  have f0 : ∀ t ≤ (0 : ℝ), φ t = t := fun t ht => by simp [hφ, ht]
  have f2 : ∀ t, (1 : ℝ) ≤ t → φ t = t := fun t ht => by
    rcases ht.eq_or_lt with h | h
    · have := f1 1; rw [e1] at this; rw [← h]; exact this
    · simp [hφ, not_le.2 h, not_le.2 (zero_lt_one.trans h)]
  have hmono : Monotone φ := by
    have m1 : MonotoneOn φ (Iic 0) := fun x hx y hy hxy => by rw [f0 x hx, f0 y hy]; exact hxy
    have m2 : MonotoneOn φ (Icc 0 1) := fun x hx y hy hxy => by
      have h1 := f1 ⟨x, hx⟩; have h2 := f1 ⟨y, hy⟩
      simp only at h1 h2; rw [h1, h2]; exact e.monotone hxy
    have m3 : MonotoneOn φ (Ici 1) := fun x hx y hy hxy => by rw [f2 x hx, f2 y hy]; exact hxy
    have m12 : MonotoneOn φ (Iic 1) := by
      have := m1.union_right m2 isGreatest_Iic (isLeast_Icc zero_le_one)
      rwa [Iic_union_Icc_eq_Iic zero_le_one] at this
    have := m12.union_right m3 isGreatest_Iic isLeast_Ici
    rw [Iic_union_Ici] at this
    exact monotoneOn_univ.1 this
  have hsurj : Function.Surjective φ := fun y => by
    rcases le_total y 0 with h | h
    · exact ⟨y, f0 y h⟩
    rcases le_total y 1 with h' | h'
    · obtain ⟨t, ht⟩ := e.surjective ⟨y, h, h'⟩
      exact ⟨t, by rw [f1, ht]⟩
    · exact ⟨y, f2 y h'⟩
  have hcont : Continuous φ := hmono.continuous_of_surjective hsurj
  -- the values
  have val : ∀ t : ℝ, qx (crv B) (φ t) = -qx (crv A) (1 - t) := fun t => by
    rcases le_total t 0 with h | h
    · rw [f0 t h, hB.low h, hA.high (by linarith), ea_pi, ea_zero]; push_cast; ring
    rcases le_total t 1 with h' | h'
    · have h1 := f1 ⟨t, h, h'⟩
      simp only at h1
      rw [h1, qx_mid (e _).2, qx_mid ⟨by linarith, by linarith⟩]
      unfold crv
      rw [he]; exact N44_1Fin.Cod.cayley_exchange _
    · rw [f2 t h', hB.high h', hA.low (by linarith), ea_pi, ea_zero]; push_cast; ring
  have g := hA.gd rb rc hbc
  have hlt : ((e c' : I) : ℝ) < e b' := by
    have : c' < b' := Subtype.coe_lt_coe.1 (by rw [eb, ec]; linarith)
    exact e.strictMono this
  have g' := hB.gd rc' rb' hlt
  have a1 : φ (-1) = -1 := f0 _ (by norm_num)
  have a2 : φ 2 = 2 := f2 _ (by norm_num)
  have hb0 := rb.1.1
  have hc1 := rc.1.2
  have g'' : Gd (qx (crv B)) (φ (-1)) (φ (c' : ℝ)) (qx (crv B)) (φ (b' : ℝ)) (φ 2) := by rw [a1, a2, f1, f1]; exact g'
  have k := (box_mono (S := univ) hcont.continuousOn (hmono.monotoneOn _) (a := -1) (b := (c' : ℝ)) (c := (b' : ℝ)) (d := 2) (by linarith [c'.2.1]) (by linarith [b'.2.2])
    (subset_univ _) (subset_univ _) g'').2
  rw [a1, a2, f1, f1] at k
  show box _ _ _ _ _ _ = -box _ _ _ _ _ _
  rw [← k, ← box_swap g, ← box_turn (e := 1) g.swap]
  simp only [val, eb, ec]
  norm_num

/-! ### The seeds -/

/-- The time of the visit of the seed `i`. -/
abbrev tm (A : Curve) (z : SeedList) (i : ℕ) : ℝ := A.firstTime {pt (z i)}

theorem shape_pth {A : Curve} (hs : N36_2Fin.Shape A) : Pth (crv A) :=
  ⟨crv_cont hs.2.2.2.1.le, fun _ ht => crv_disc hs.2.2.2.1.le ht, by unfold crv; rw [show A.run 0 = pt 0 from hs.1]; exact N5_3Fin.toRound_zero,
    by unfold crv; rw [show A.run 1 = pole from hs.2.1]; exact N5_3Fin.toRound_pole⟩

theorem seed_reg {A : Curve} {z : SeedList} (hs : A.trace ⊆ closure half) (hd : A.denseVisits z) (i : ℕ) : Reg (crv A) (tm A z i) := by
  refine ⟨N44_1Fin.Cod.visit_mem A _, fun s hs' e => ?_⟩
  have h1 := N5_3Fin.injOn_toRound (run_cl hs hs') (run_cl hs (N44_1Fin.Cod.visit_mem A _)) e
  rw [N44_1Fin.Cod.visit_run hd i] at h1
  exact N44_1Fin.Cod.visit_only hd hs' h1

/-- **It is enough to look at the seeds.** -/
theorem nox_seeds {A : Curve} {z : SeedList} (hs : N36_2Fin.Shape A) (hd : A.denseVisits z) (h : ∀ i j, tm A z i < tm A z j → Mz A (tm A z i) (tm A z j) = 0) :
    Nox (crv A) := by
  refine nox_of_reg (shape_pth hs) (S := range (tm A z)) ?_ hd.2 ?_
  · rintro _ ⟨i, rfl⟩; exact seed_reg hs.2.2.2.1.le hd i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij; exact h i j hij

/-- **The reversed filling at the seeds.** -/
theorem seeds_rev {A B : Curve} {z z' : SeedList} (hA : N36_2Fin.Shape A) (hB : N36_2Fin.Shape B) (hd : A.denseVisits z) (hd' : B.denseVisits z')
    (hz : ∀ i, exchange (pt (z i)) = pt (z' i)) (hr : A.rev.map exchange = B) {i j : ℕ} (hij : tm A z i < tm A z j) :
    tm B z' j < tm B z' i ∧ Mz B (tm B z' j) (tm B z' i) = -Mz A (tm A z i) (tm A z j) := by
  obtain ⟨e, he⟩ := N48_3Fin.pair_run (K := 0) (G := fun _ => A) (g := 0) hA
  have hBe : N48_1Fin.pairG 0 (fun _ => A) (0 : HField) = A.rev.map exchange := N48_1Fin.rev_exchange A
  rw [hBe, hr] at he
  let s : ℕ → I := fun i => unitInterval.symm ⟨tm A z i, N44_1Fin.Cod.visit_mem A _⟩
  have hs : ∀ i, (s i : ℝ) = 1 - tm A z i := fun i => rfl
  have ht : ∀ i, (e (s i) : ℝ) = tm B z' i := fun i => N44_1Fin.Cod.visit_only hd' (e _).2 (by
    rw [he, hs, sub_sub_cancel, N44_1Fin.Cod.visit_run hd i, hz])
  have k := mz_rev he (shape_pth hA) (shape_pth hB) (seed_reg hA.2.2.2.1.le hd i) (seed_reg hA.2.2.2.1.le hd j) hij (hs i) (hs j)
    (by rw [ht]; exact seed_reg hB.2.2.2.1.le hd' i) (by rw [ht]; exact seed_reg hB.2.2.2.1.le hd' j)
  rw [ht, ht] at k
  refine ⟨?_, k⟩
  rw [← ht i, ← ht j]
  exact e.strictMono (Subtype.coe_lt_coe.1 (by rw [hs, hs]; linarith))

end IGBlueprint.Lib.N68_4Fin
