import IGBlueprint.Lib.N50_2FinEpl
import IGBlueprint.Lib.N43_2FinCtc
import IGBlueprint.Lib.N36_2FinAsmA

/-!
# Node 50.2, `TailStep`: the rays of near seeds in the half-plane merge near the seed

`Mrg x y I J S a b s t`: the paths `x`, `y` with live times `I`, `J` meet at the times `s`, `t`, are in `S` before, and follow each other
afterwards up to times which are as late as one likes. `merge_half`: this holds for all late seeds of a sequence which converges fast enough.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N50_2Fin.TailE

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N31_1Fin (Joined)
open IGBlueprint.Lib.N43_2Fin (Xr lev before_exit copy_plane plane_contact Blocks exists_lev lev_mono ae_fine_half path_of_fine)

/-- Two paths meet at `s`, `t` and go on together. -/
structure Mrg (x y : ℝ → ℂ) (I J : Set ℝ) (S : Set ℂ) (a b : ℂ) (s t : ℝ) : Prop where
  hs : s ∈ I
  ht : t ∈ J
  low : ∀ r ≤ s, x r ∈ S
  low' : ∀ r ≤ t, y r ∈ S
  ne : x s ≠ a
  ne' : y t ≠ b
  far : ∀ c ∈ I, ∀ c' ∈ J, ∃ T ∈ I, ∃ T' ∈ J, c < T ∧ c' < T' ∧ ∃ (e : Ici s ≃o Ici t) (hT : s ≤ T), (e ⟨T, hT⟩ : ℝ) = T' ∧
    ∀ r : Ici s, (r : ℝ) ≤ T → y (e r) = x r

theorem co_of_mat {x y : ℝ → ℂ} {s t : ℝ} (h : Mat x y s t) : Co x y s t := by
  obtain ⟨e, he⟩ := h
  have h0 : ((e ⟨s, self_mem_Ici⟩ : Ici t) : ℝ) = t := by
    refine le_antisymm ?_ (e ⟨s, self_mem_Ici⟩).2
    have h1 : e ⟨s, self_mem_Ici⟩ ≤ e (e.symm ⟨t, self_mem_Ici⟩) := e.monotone (e.symm ⟨t, self_mem_Ici⟩).2
    rw [e.apply_symm_apply] at h1; exact h1
  refine ⟨s + 1, by linarith, fun r => e ⟨max r s, mem_Ici.2 (le_max_right _ _)⟩, ?_, ?_, ?_, ?_⟩
  · show ((e ⟨max s s, _⟩ : Ici t) : ℝ) = t
    have h1 : (⟨max s s, mem_Ici.2 (le_max_right _ _)⟩ : Ici s) = ⟨s, self_mem_Ici⟩ := Subtype.ext (max_self s)
    exact (congrArg (fun u : Ici s => (e u : ℝ)) h1).trans h0
  · exact (continuous_subtype_val.comp (e.continuous.comp ((continuous_id.max continuous_const).subtype_mk _))).continuousOn
  · intro r hr r' hr' hlt
    refine e.strictMono (show max r s < max r' s from ?_)
    rw [max_eq_left hr.1, max_eq_left hr'.1]; exact hlt
  · intro r hr
    rw [he]; show x (max r s) = x r; rw [max_eq_left hr.1]

variable {k : ℝ} {b : Steps} {a : ℂ}

/-- The seeds. -/
def sds (a : ℂ) (v : ℕ → ℂ) : Option ℕ → ℂ | none => a | some n => v n

theorem alive_down {γ : Ray} {z : ℂ} {t : ℝ} (ht : t ∈ N25_6Fin.Alive (around hWin z) γ) {s : ℝ} (hs : s ≤ t) :
    s ∈ N25_6Fin.Alive (around hWin z) γ := ht.imp fun _ h => hs.trans h

/-- **Near seeds merge in the half-plane.** -/
theorem merge_half (hk : flowing k) (hb : b.valid) {S : Set ℂ} (hS : S.Countable) (hSH : S ⊆ H) {R : ℝ} (hR : 0 < R) (hRH : closedBall a R ⊆ H)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hrR : ∀ n, r n ≤ R) :
    ∃ ρ : ℕ → ℝ, (∀ n, 0 < ρ n) ∧ ∀ v : ℕ → ℂ, (∀ n, v n ∈ S ∧ v n ≠ a ∧ ‖v n - a‖ < ρ n) →
      ∀ᵐ h ∂b.law, ∀ᶠ n in atTop, ∀ e : Side, ∃ s t, Mrg (Xr k (ang e) b a h) (Xr k (ang e) b (v n) h) (N43_2Fin.Lv k (ang e) b a h)
        (N43_2Fin.Lv k (ang e) b (v n) h) (closedBall a (r n)) a (v n) s t := by
  obtain ⟨F, hF⟩ : ∃ F, PlaneVersion (sd k) F := (graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk).2.1
  have haH : a ∈ H := hRH (mem_closedBall_self hR.le)
  obtain ⟨ρ, hρ, h1⟩ := rate_plane hk hF hS a hr
  refine ⟨fun n => min (ρ n) R, fun n => lt_min (hρ n) hR, fun v hv => ?_⟩
  have hvH : ∀ n, v n ∈ H := fun n => hSH (hv n).1
  have hsd : ∀ i, sds a v i ∈ H := fun i => by cases i; exacts [haH, hvH _]
  have hQ : ∀ᵐ g ∂plaw (sd k), g ∈ {g | (∀ᶠ n in atTop, Both F a (v n) (closedBall a (r n)) g) ∧
      (∀ n, ∀ e : Side, ∀ s t, ln F (ang e) a g s = ln F (ang e) (v n) g t → Blocks (ln F (ang e) a g) (ln F (ang e) (v n) g) s t ∨
        Mat (ln F (ang e) a g) (ln F (ang e) (v n) g) s t) ∧ ∀ i, ∀ e : Side, ∀ t, ln F (ang e) (sds a v i) g t ≠ sds a v i} := by
    refine (h1 v fun n => ⟨(hv n).1, (hv n).2.1, (hv n).2.2.trans_le (min_le_left _ _)⟩).and ((ae_all_iff.2 fun n => ae_all_iff.2 fun e => ?_).and
      (ae_all_iff.2 fun i => ae_all_iff.2 fun e => ?_))
    · have h2 := plane_contact hk hF (ang e) 0 (v n) a
      rw [show ang e + ((0 : ℤ) : ℝ) * π = ang e by simp] at h2
      exact h2
    · filter_upwards [ae_ray hk hF (ang e) (sds a v i)] with g h2 using h2.ne_seed
  have hC := copy_plane (ι := Option ℕ × Side) hk hF hb (fun i => sds a v i.1) (fun i => ang i.2) (fun i => hsd i.1) hQ
  obtain ⟨N₀, hN₀⟩ := exists_lev (isCompact_closedBall a R) hRH
  have hvN : ∀ n, v n ∈ points (lev N₀) := fun n =>
    hN₀ (by rw [mem_closedBall, dist_eq_norm]; exact ((hv n).2.2.trans_le (min_le_right _ _)).le)
  have haN : a ∈ points (lev N₀) := hN₀ (mem_closedBall_self hR.le)
  filter_upwards [hC, ae_all_iff.2 fun i : Option ℕ => ae_all_iff.2 fun e : Side => ae_fine_half (θ := ang e) hk hb (hsd i)] with h h2 h3
  obtain ⟨g₀, ⟨hj, -, hne⟩, -, h5⟩ := h2 N₀
  filter_upwards [hj] with n hn e
  obtain ⟨s, t, hm, hs, ht⟩ := hn e
  obtain ⟨T, hT, b1, b2, b3⟩ := h5 (none, e) haN
  obtain ⟨T', hT', c1, c2, c3⟩ := h5 (some n, e) (hvN n)
  simp only [sds] at hT b1 b2 b3 hT' c1 c2 c3
  have hsub : closedBall a (r n) ⊆ points (lev N₀) := (closedBall_subset_closedBall (hrR n)).trans hN₀
  have d1 : s < T := by
    by_contra hcon
    exact b2 (by rw [b3 T le_rfl]; exact hsub (hs T (not_lt.1 hcon)))
  have d2 : t < T' := by
    by_contra hcon
    exact c2 (by rw [c3 T' le_rfl]; exact hsub (ht T' (not_lt.1 hcon)))
  have hsI := alive_down hT d1.le
  have htJ := alive_down hT' d2.le
  refine ⟨s, t, ⟨hsI, htJ, fun u hu => ?_, fun u hu => ?_, ?_, ?_, fun c hc c' hc' => ?_⟩⟩
  · rw [b3 u (hu.trans d1.le)]; exact hs u hu
  · rw [c3 u (hu.trans d2.le)]; exact ht u hu
  · rw [b3 s d1.le]; exact hne none e s
  · rw [c3 t d2.le]; exact hne (some n) e t
  have f1 := h3 none e
  have f2 := h3 (some n) e
  obtain ⟨n₁, hn₁⟩ := before_exit haH f1 hc
  obtain ⟨n₂, hn₂⟩ := before_exit (hvH n) f2 hc'
  obtain ⟨n₃, hn₃⟩ := before_exit haH f1 hsI
  obtain ⟨n₄, hn₄⟩ := before_exit (hvH n) f2 htJ
  set N := max (max n₁ n₂) (max (max n₃ n₄) N₀)
  obtain ⟨g, ⟨-, hg, -⟩, -, h6⟩ := h2 N
  have hNN : N₀ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have i1 := (hn₁ N ((le_max_left _ _).trans (le_max_left _ _))).2
  have i2 := (hn₂ N ((le_max_right _ _).trans (le_max_left _ _))).2
  have i3 := (hn₃ N ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))).2
  have i4 := (hn₄ N ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))).2
  obtain ⟨U, hU, p1, p2, p3⟩ := h6 (none, e) (lev_mono hNN haN)
  obtain ⟨U', hU', q1, q2, q3⟩ := h6 (some n, e) (lev_mono hNN (hvN n))
  simp only [sds] at hU p1 p2 p3 hU' q1 q2 q3
  have j3 := i3 U p2
  have j4 := i4 U' q2
  have hst : ln F (ang e) a g s = ln F (ang e) (v n) g t := by
    rw [← p3 s j3.le, ← q3 t j4.le, b3 s d1.le, c3 t d2.le]; exact hm.pos
  rcases hg n e s t hst with h7 | ⟨E, hE⟩
  · have e1 : ∀ᶠ u in 𝓝 s, ln F (ang e) a g₀ u = ln F (ang e) a g u := by
      filter_upwards [gt_mem_nhds d1, gt_mem_nhds j3] with u hu hu'
      rw [← b3 u (le_of_lt hu), ← p3 u (le_of_lt hu')]
    have e2 : ∀ᶠ u in 𝓝 t, ln F (ang e) (v n) g₀ u = ln F (ang e) (v n) g u := by
      filter_upwards [gt_mem_nhds d2, gt_mem_nhds j4] with u hu hu'
      rw [← c3 u (le_of_lt hu), ← q3 u (le_of_lt hu')]
    exact absurd (co_of_mat hm) (h7.of_eq e1 e2).1
  have k1 : U' ≤ E ⟨U, j3.le⟩ := by
    by_contra hcon
    have hlt := not_le.1 hcon
    refine p2 ?_
    have h8 := hE ⟨U, j3.le⟩
    rw [p3 U le_rfl, show ln F (ang e) a g U = _ from h8.symm, ← q3 _ hlt.le]
    exact q1 _ hlt
  have k2 : (E ⟨U, j3.le⟩ : ℝ) ≤ U' := by
    have h9 : (U : ℝ) ≤ E.symm ⟨U', j4.le⟩ := by
      by_contra hcon
      have hlt := not_le.1 hcon
      refine q2 ?_
      have h8 := hE (E.symm ⟨U', j4.le⟩)
      rw [E.apply_symm_apply] at h8
      rw [q3 U' le_rfl, show ln F (ang e) (v n) g U' = _ from h8, ← p3 _ hlt.le]
      exact p1 _ hlt
    have h10 : E ⟨U, j3.le⟩ ≤ E (E.symm ⟨U', j4.le⟩) := E.monotone h9
    rw [E.apply_symm_apply] at h10
    exact h10
  have k3 : (E ⟨U, j3.le⟩ : ℝ) = U' := le_antisymm k2 k1
  refine ⟨U, hU, U', hU', i1 U p2, i2 U' q2, E, j3.le, k3, fun u hu => ?_⟩
  have h11 : (E u : ℝ) ≤ U' := by rw [← k3]; exact E.monotone (show u ≤ ⟨U, j3.le⟩ from hu)
  rw [q3 _ h11, p3 _ hu]
  exact hE u

end IGBlueprint.Lib.N50_2Fin.TailE
