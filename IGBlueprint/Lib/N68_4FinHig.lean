import IGBlueprint.Lib.N68_4FinHgh
import IGBlueprint.Lib.N68_4FinEnd

/-!
# Node 68.4 for `8 ≤ K`: no winding

`nox_fills`: a curve which visits the seeds in the order of the arms has no two intervals which wind around each other. `high_ae`: this holds almost surely for each filling
of 44.1 (`highOrder`), for every two-ended word. Inputs: 43.3 and 43.4, which are
proved.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N44_1Fin

variable {z : SeedList} {a : Side → ℕ → Curve} {c : Curve} {σ : ℕ → ℝ}

theorem crv_pth (hc : Crosses c) : Pth (crv c) :=
  ⟨crv_cont hc.2.2.le, fun _ ht => crv_disc hc.2.2.le ht, by unfold crv; rw [show c.run 0 = pt 0 from hc.1]; exact N5_3Fin.toRound_zero,
    by unfold crv; rw [show c.run 1 = pole from hc.2.1]; exact N5_3Fin.toRound_pole⟩

/-- The curve is a walk through the seeds. -/
theorem walk_of (L : Legs z a) (h : Fills z a c) : Walk z a c fun i => c.firstTime {pt (z i)} := by
  have hz := L.seeds
  refine ⟨fun i => Cod.time_pos h.cross h.visits hz i, fun i j => ?_, fun s hs t ht hst => Cod.time_between h.visits.2 hs.1 hst ht.2, fun i => Cod.visit_run h.visits i, h.cross.1, h.cross.2.1⟩
  rw [← h.order]; rfl

/-- **No winding.** -/
theorem nox_fills (L : Legs z a) (h : Fills z a c) : Nox (crv c) := by
  have W := walk_of L h
  have hp := crv_pth h.cross
  have hcl : ∀ t ∈ Icc (0 : ℝ) 1, c.run t ∈ closure half := fun t ht => run_cl h.cross.2.2.le ht
  set τ : ℕ → ℝ := fun i => c.firstTime {pt (z i)} with hτ
  have val : ∀ i, crv c (τ i) = seed z i := fun i => by unfold crv; rw [W.val i]; rfl
  have t01 : ∀ i, τ i ∈ Icc (0 : ℝ) 1 := fun i => ⟨(W.time i).1.le, (W.time i).2.le⟩
  refine nox_of_reg hp (S := range τ) ?_ W.dense_times ?_
  · rintro _ ⟨i, rfl⟩
    refine ⟨t01 i, fun s hs e => W.once L hs ?_⟩
    rw [val i] at e
    exact N5_3Fin.injOn_toRound (hcl s hs) (subset_closure (L.seed_half i)) e
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    -- a seed between
    obtain ⟨m, hm⟩ := W.dense _ (t01 i) _ (t01 j) hij
    have b1 : seed z i ∈ bef a m := L.before_iff.1 ((W.lt i m).2 hm.1)
    have b2 : seed z j ∈ aft a m := L.before_aft.1 ((W.lt m j).2 hm.2)
    obtain ⟨S, m1, m2⟩ := L.split_all m
    obtain ⟨φ₁, h1, φ₂, h2, hB, hA⟩ := side_angles L m
    obtain ⟨κ₁, θ₁, k1, d1, s1, e1, hθ₁⟩ := exit_circle S.openB S.preB b1 m1 (L.seed_norm i) (by simp)
    obtain ⟨κ₂, θ₂, k2, d2, s2, e2, hθ₂⟩ := exit_circle S.openC S.preC b2 m2 (L.seed_norm j) (by simp)
    have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have t1 := hB θ₁ hθ₁ (e1 ▸ (d1 1 o1).2)
    have t2 := hA θ₂ hθ₂ (e2 ▸ (d2 1 o1).2)
    -- the curve on both sides of the time of the seed `m`
    have dis : ∀ {T T' : Set ℂ} {U : Set ℝ}, IsOpen T' → Disjoint T T' → IsOpen U → (∀ l, τ l ∈ U → seed z l ∈ T) → ∀ t ∈ Icc (0 : ℝ) 1, t ∈ U → ∀ x ∈ T', ‖x‖ ≤ 1 → x ≠ crv c t := by
      intro T T' U hT' hd hU hs t ht htU x hx hx1 e
      have h3 : c.run t ∈ closure half ∩ cayley ⁻¹' T'ᶜ := by
        refine W.close (F := closure half ∩ cayley ⁻¹' T'ᶜ) hU ?_ (fun l hl => ⟨subset_closure (L.seed_half l), fun h' => disjoint_left.1 hd (hs l hl) h'⟩) ht htU
        exact N5_3Fin.continuousOn_toRound.preimage_isClosed_of_isClosed isClosed_closure hT'.isClosed_compl
      exact h3.2 (by rw [e] at hx; exact hx)
    refine collar hp (t01 i) (t01 j) k1 k2 (fun t ht => (d1 t ht).1) (fun t ht => (d2 t ht).1) (s1.trans (val i).symm) (s2.trans (val j).symm) e1 e2 hθ₁ hθ₂ ?_ ?_ ?_ ?_
    · rcases t2 with t2 | t2
      · exact Or.inr ⟨t2.trans t1.1, t2.trans h1.2⟩
      · exact Or.inl ⟨t1.2.trans t2, h2.1.trans t2⟩
    · intro s hs t ht
      exact dis (T := aft a m) (U := Ioi (τ m)) S.openB S.disj.symm isOpen_Ioi (fun l hl => L.before_aft.1 ((W.lt m l).2 hl)) t ⟨(t01 j).1.trans ht.1, ht.2⟩ (hm.2.trans_le ht.1)
        _ (d1 s hs).2 (d1 s hs).1
    · intro s hs t ht
      exact dis (T := bef a m) (U := Iio (τ m)) S.openC S.disj isOpen_Iio (fun l hl => L.before_iff.1 ((W.lt l m).2 hl)) t ⟨ht.1, ht.2.trans (t01 i).2⟩ (ht.2.trans_lt hm.1)
        _ (d2 s hs).2 (d2 s hs).1
    · intro s hs t ht e
      exact disjoint_left.1 S.disj (d1 s hs).2 (e ▸ (d2 t ht).2)

/-- **`8 ≤ K`**: no winding, almost surely. -/
theorem high_ae (h43 : N43_3Fin.Statement N43_3Fin.flip) (h44 : N43_4Fin.Statement) {K : ℝ} {w : Word} {G : HGraph} (hK : 8 ≤ K) (hw : w.twoEnded K)
    (hG : N44_1Fin.highOrder N43_3Fin.flip K w G) : ∀ᵐ g ∂w.field K, (G g).trace ⊆ closure half ∧ Nox (crv (G g)) := by
  obtain ⟨z, hz, -⟩ := list_through (v := Complex.I) (show 0 < Complex.I.im by simp)
  obtain ⟨h1, h2⟩ := highFill_spec steps h43 h44 hK hw
  filter_upwards [h2 z hz, highOrder_unique steps hG h1] with g a1 a2
  rw [a2]
  exact ⟨a1.2.cross.2.2.le, nox_fills a1.1 a1.2⟩

end IGBlueprint.Lib.N68_4Fin
