import IGBlueprint.Lib.N27_6FinGeo

/-!
# Node 27.6: step 1, the terminal index exists

`geometry : Geometry`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N24_3Fin hiding back
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall nst mem_H Rig

variable {W : WallCollar} {U : Window} {γ : Ray} {x : ℝ} {p : Seed} {j : ℤ} {m : ℂ → ℝ}

theorem exists_index (h : Nice U γ) (hp : p.good) (hU : properData U m) (hW : W.good p U m) (hl : W.lands U p γ j x)
    (hnp : ¬ Ray.lands U 0 γ pole)
    (hX : ∀ (n₀ : ℕ) (s : ℚ), (s : ℝ) < Ray.endTime U γ n₀ → (γ n₀).X s ∈ Ioo 0 (2 * π)) :
    ∃ j', (W.arm U p γ j).terminalIndex x j' := by
  have hF := h.fine
  obtain ⟨s, C, h1, h2⟩ := lands_cut h hU hW hl hnp
  obtain ⟨n₀, hn⟩ := hF.walks.level C.mem
  have hsub : (γ n₀).trace s ⊆ points U := by
    rintro w (rfl | ⟨u, hu, rfl⟩)
    · exact hU.2.2.1
    · exact hF.walks.inside n₀ u ((mem_Iic.1 hu).trans hn.le)
  obtain ⟨ε₀, hε₀, A, h3⟩ := exists_corridor hn.le (hF.walks.geo n₀) hsub hW C.hx
  have hx0 : |x - x| < ε₀ := by simpa using hε₀
  obtain ⟨hA, h4⟩ := h3 hF rfl hn C hx0
  obtain ⟨o, hoa, hv, -⟩ := exists_opening (w := -(γ n₀).U s) (x := (γ n₀).X s) (ρ := p.ρ) (hX n₀ s hn) hp.2
  have how : o.a.w = -(γ n₀).U s := by rw [hoa]; rfl
  have hz : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  obtain ⟨G, k₀, Q, δ, D⟩ := h4 o hz how
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, L⟩ := D.tip.logs
  obtain ⟨a, n₁, -, -, -, hturn⟩ := exists_turn D.tip L (D.wall hW.1) hW.2.1 hW.2.2.1 hW.2.2.2.1
  obtain ⟨η, hη, hrun⟩ := corridor_run how D hW (ζ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨v, y₁, hy1, hy2, hy3, hvc, hv0, hv, hlim, harc⟩ := hrun hF rfl rfl hn C hA (by simpa using hη)
  have h5 := hturn (I := Alive U γ) (v := lg U γ) (q := v) (s₀ := s) (t₁ := y₁) (by linarith [hy1.1]) hy2
    (isOpen_alive hF.walks) C.mem harc hlim ⟨s, C.mem, fun r hr w hw h4 h5 => by
      have := h2 r hr w hw h4.le h5.le
      simpa [lg, deck] using this⟩
  exact ⟨_, (C.index hF hy3 hv h5).2 rfl⟩

/-- **Step 1.** -/
theorem geometry : Geometry := by
  intro p U m W hp hq hU hW
  obtain ⟨hstd, hstdQ, hnice⟩ := max_std hp hq hU
  have hprob := (rec_lawG hp hq hU 0 0).1
  have h1 : ∀ᵐ x ∂maximal p U m, ∀ (n₀ : ℕ) (s : ℚ), (s : ℝ) < Ray.endTime U x.1 n₀ → (x.1 n₀).X s ∈ Ioo 0 (2 * π) := by
    refine ae_all_iff.2 fun n₀ => ae_all_iff.2 fun s => ?_
    obtain ⟨-, -, -, κ, -, -, hR⟩ := rec_lawG hp hq hU n₀ s
    exact hR.mono fun x hx h => (hx h).X
  have h2 : ∀ᵐ γ ∂(maximal p U m).map Prod.fst, ∀ (n₀ : ℕ) (s : ℚ), (s : ℝ) < Ray.endTime U γ n₀ →
      (γ n₀).X s ∈ Ioo 0 (2 * π) := N22_1Fin.ae_map_of_ae' measurable_fst hstd hstdQ h1
  filter_upwards [hnice, h2, noPole p U m W hp hq hU hW] with γ hn hX h3 j x hl e
  obtain ⟨j', hj⟩ := exists_index hn hp hU hW hl (h3 j x hl) hX
  obtain ⟨s, C, -⟩ := lands_cut hn hU hW hl (h3 j x hl)
  exact ⟨⟨_, j', hj, rfl⟩, C.sector hn.fine (hU.2.2.1) hW.1 hW.2.2.2.2.1 hW.2.2.2.2.2.1 e j⟩

end IGBlueprint.Lib.N27_6Fin
