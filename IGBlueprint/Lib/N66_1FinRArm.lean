import IGBlueprint.Lib.N66_1FinRRid
import IGBlueprint.Lib.N66_1FinRRay
import IGBlueprint.Lib.N66_1FinDefs
import IGBlueprint.Lib.N65_3FinRoo
import IGBlueprint.Lib.N65_4FinMat
import IGBlueprint.Lib.N49_5FinMvb

/-!
# Node 66.1, `ReadStep`: the banks in the cover

`Bnk`: a bank `J` of the cover with its secants `a`, as the passage `cp J a`. `ae_ride`: almost surely, near each time at which the image of the
bank is in the open half-plane, the bank has the heights of its colour, for one number of turns, and side charts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath Fol Fine)
open IGBlueprint.Lib.N28_4Fin (Germ)

/-- A simple curve of the closed half-plane from `0` to the pole, and its secants. -/
structure Bnk (u : ℂ) (J : Curve) (a : ℝ → ℝ → ℝ) : Prop where
  simple : J.Simple
  zero : J.run 0 = pt 0
  fin : J.run 1 = pole
  sub : J.trace ⊆ closure half
  cts : ContinuousOn (coverOut u) J.trace
  sec : startingSecants J a

/-- The bank as a passage. -/
def cp (J : Curve) (a : ℝ → ℝ → ℝ) : Passage := ⟨Ioo 0 1, fun t => value (J.run t), a, 0⟩

/-- The offset of the colour `s` with `n` turns. -/
def offs (k : ℝ) (s : Side) (n : ℤ) : ℝ := -s.θ * chi k + n * (2 * π * chi k)

variable {u : ℂ} {J : Curve} {a : ℝ → ℝ → ℝ} {t : ℝ}

theorem Bnk.ne_pole (h : Bnk u J a) (ht : t ∈ Ico (0 : ℝ) 1) : J.run t ≠ pole := fun e =>
  ht.2.ne (h.simple ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans h.fin.symm))

theorem Bnk.ne_zero (h : Bnk u J a) (ht : t ∈ Ioc (0 : ℝ) 1) : J.run t ≠ pt 0 := fun e =>
  ht.1.ne' (h.simple ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h.zero.symm))

theorem Bnk.pt (h : Bnk u J a) (ht : t ∈ Ico (0 : ℝ) 1) : pt ((cp J a).pos t) = J.run t := N17_2Chart.pt_value (h.ne_pole ht)

theorem Bnk.mem (h : Bnk u J a) (ht : t ∈ Ioo (0 : ℝ) 1) : J.run t ∈ closure half := h.sub ⟨t, Ioo_subset_Icc_self ht, rfl⟩

theorem Bnk.pos_cont (h : Bnk u J a) : ContinuousOn (cp J a).pos (Ico 0 1) := fun t ht =>
  ((N59_2Fin.continuousAt_value' (h.ne_pole ht)).comp (N17_2Window.continuous_run J).continuousAt).continuousWithinAt

theorem Bnk.path (h : Bnk u J a) : IsPath (cp J a) := by
  refine ⟨ordConnected_Ioo, fun s hs => ?_⟩
  have hs' : s ∈ Ioo (0 : ℝ) 1 := hs
  obtain ⟨d, hd, hdI⟩ : ∃ d > 0, Icc (s - d) (s + d) ⊆ Ioo (0 : ℝ) 1 := by
    refine ⟨min s (1 - s) / 2, half_pos (lt_min hs'.1 (by linarith [hs'.2])), fun x hx => ?_⟩
    have h1 := min_le_left s (1 - s); have h2 := min_le_right s (1 - s)
    exact ⟨by linarith [hx.1, hs'.1], by linarith [hx.2, hs'.2]⟩
  have hI : Icc (s - d) (s + d) ⊆ Ico (0 : ℝ) 1 := hdI.trans Ioo_subset_Ico_self
  refine ⟨d, hd, hdI, h.pos_cont.mono hI, fun x hx y hy e => ?_, h.sec.1.1.mono fun q hq => ⟨hI hq.1, hI hq.2.1, hq.2.2⟩,
    fun q hq => h.sec.1.2 q ⟨hI hq.1, hI hq.2.1, hq.2.2⟩⟩
  refine h.simple (Ioo_subset_Icc_self (hdI hx)) (Ioo_subset_Icc_self (hdI hy)) ?_
  rw [← h.pt (hI hx), ← h.pt (hI hy), e]

/-- The image is in the half-plane only at points of the half-plane. -/
theorem Bnk.up (h : Bnk u J a) (hu : u ∈ H) (ht : t ∈ Ioo (0 : ℝ) 1) (hh : coverOut u (J.run t) ∈ half) : (cp J a).pos t ∈ H := by
  obtain ⟨z, hz, e⟩ := (N49_5Fin.cover_half hu (h.mem ht) (h.ne_zero ⟨ht.1, ht.2.le⟩)).1 hh
  have : (cp J a).pos t = z := by show value (J.run t) = z; rw [← e]; rfl
  rw [this]; exact hz

theorem Bnk.cov_pos (h : Bnk u J a) (ht : t ∈ Ico (0 : ℝ) 1) : cov u ((cp J a).pos t) = value (coverOut u (J.run t)) := by
  show value (coverOut u (IGBlueprint.pt ((cp J a).pos t))) = _
  rw [h.pt ht]

/-- **The rides of the banks.** -/
theorem ae_ride (hi : Inputs) {K : ℝ} {w : Word} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K,
    ∀ s a, startingSecants (joined (fusedAt K w g u) s) a → Bnk u (joined (fusedAt K w g u) s) a ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, coverOut u ((joined (fusedAt K w g u) s).run t) ∈ half →
        ∃ n : ℤ, ∀ᶠ r in 𝓝 t, Cbk (dual K) u (centeredOut (dual K) g) (reoff (cp (joined (fusedAt K w g u) s) a) (offs (dual K) s n)) r ∧
          Sided H (cp (joined (fusedAt K w g u) s) a) r := by
  obtain ⟨n, hn, hn'⟩ := N65_3Fin.exists_list
  filter_upwards [hi.h645 K w u hK hw hu, N65_3Fin.rootStep hi.h35 hi.h57 K w u hK hw hu, hi.ride K w u hK hw hu _ hn, list_seat u hK]
    with g hg hR hr hl s a ha
  set d := fusedAt K w g u with hd
  set J := joined d s with hJ
  obtain ⟨b1, b2, b3, b4, -⟩ := N65_4Fin.joined_bank (d := d) hu hg hR s
  have hB : Bnk u J a := ⟨b1, b2, b3, b4, N65_4Fin.out_joined (d := d) hu hg hR s, ha⟩
  refine ⟨hB, fun t ht hh => ?_⟩
  obtain ⟨ψ, hψ, hψm⟩ := N65_4Fin.cover_pic hu b1 (fun r hr => hB.ne_zero hr) hB.cts
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hψt : ψ t ∈ Ioo (0 : ℝ) 1 := by
    have h1 := hψm ⟨le_rfl, zero_le_one⟩ ht' ht.1
    have h2 := hψm ht' ⟨zero_le_one, le_rfl⟩ ht.2
    rw [hψ.zero] at h1; rw [hψ.one] at h2; exact ⟨h1, h2⟩
  have hrun : (parentArm d s).run (ψ t) ∈ half := by
    show (J.map (coverOut u)).run (ψ t) ∈ half
    rw [hψ.run t ht']; exact hh
  obtain ⟨i, τ, hτ, G⟩ := hr s (ψ t) hψt hrun
  have hin : planeList (n i) ∈ H := hn.1 (mem_range_self i)
  obtain ⟨hF, hS⟩ := hl (n i) s hin
  have hτ' : τ ∈ (N65_3Fin.lray d s (n i)).I := hτ
  -- the germ of the image of the bank along the ray
  have G1 : Germ (fun r => cov u ((cp J a).pos r)) (fun x => value ((parentArm d s).run x)) t (ψ t) := by
    refine ⟨min t (1 - t) / 2, half_pos (lt_min ht.1 (by linarith [ht.2])), ψ, rfl, ?_⟩
    have hsub : Icc (t - min t (1 - t) / 2) (t + min t (1 - t) / 2) ⊆ Ioo (0 : ℝ) 1 := fun x hx => by
      have h1 := min_le_left t (1 - t); have h2 := min_le_right t (1 - t)
      exact ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
    refine ⟨hψ.cts.mono (hsub.trans Ioo_subset_Icc_self), hψm.mono (hsub.trans Ioo_subset_Icc_self), fun r hr => ?_⟩
    show value ((J.map (coverOut u)).run (ψ r)) = _
    rw [hψ.run r (Ioo_subset_Icc_self (hsub hr)), hB.cov_pos (Ioo_subset_Ico_self (hsub hr))]
  have G2 : Germ (N43_2Fin.Xr (dual K) s.θ (w.outerSteps K) (planeList (n i)) (centeredOut (dual K) g)) (N65_3Fin.lray d s (n i)).pos τ τ := by
    have hop := (hF.isPath (p := .flow (dual K) 0 0) (θ := s.θ) (j := 0)).arc τ hτ
    obtain ⟨δ, hδ, h1, -⟩ := hop
    exact ⟨δ, hδ, id, rfl, continuousOn_id, strictMonoOn_id, fun r hr => hF.pos_eq (h1 hr)⟩
  obtain ⟨m, hm⟩ := ride_cbk (k := dual K) (h := centeredOut (dual K) g) hu hB.path ht (hB.up hu ht hh) (l := N65_3Fin.lray d s (n i)) (hF.isPath) hτ' ((G1.trans G).trans G2)
    (hS τ hτ')
  refine ⟨m, ?_⟩
  have ho : (N65_3Fin.lray d s (n i)).offset = -s.θ * chi (dual K) := by
    show -s.θ * _ - ((0 : ℤ) : ℝ) * _ = _
    rw [Int.cast_zero, zero_mul, sub_zero]; rfl
  rw [ho] at hm
  exact hm

end IGBlueprint.Lib.N66_1Fin
