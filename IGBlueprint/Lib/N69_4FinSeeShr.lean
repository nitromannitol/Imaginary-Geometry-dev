import IGBlueprint.Lib.N69_4FinSeeNr
import IGBlueprint.Lib.N69_4FinSeeFld
import IGBlueprint.Lib.N69_1FinGrs

/-!
# Node 69.4, `SeedStep`: smaller neighbourhoods of the target

`shrink`: the data `Grm` with a smaller time. `early_small`: the chambers before a small time have small preimages in a chart. `free_in`: a free point of the line
near the target is in an early chamber.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N69_1Fin

variable {u : ℂ} {Z : BankPair} {X : Curve} {a c : Passage} {m : ℤ} {b b' T T' T₀ R δ : ℝ} {κ : Side → ℝ → ℝ} {C : Chamber} {l e : Side → ℝ}
  {ϑ : ℝ → ℂ} {Θ : SphereMap}

/-- One bank is far down at small times. -/
theorem down_time (G : Grm u Z X a c m b T T' κ) (s : Side) (B : ℝ) : ∃ t₁ ∈ Ioo 0 T', ∀ t ∈ Ioo 0 t₁, (sh a c m s (κ s t)).re < B := by
  have H := G.pr
  have hlo : ∀ᶠ x in atBot, (sh a c m s x).re < B := by
    cases s
    · refine (H.lc.lo.eventually_lt_atBot B).mono fun x hx => ?_
      show (deck m (c.pos x)).re < B
      simpa [deck] using hx
    · exact H.la.lo.eventually_lt_atBot B
  obtain ⟨R, hR⟩ := hlo.exists_forall_of_atBot
  have hm0 : T / 2 ∈ Ioo 0 T' := G.sub' ⟨by linarith [G.T0], by linarith [G.T0]⟩
  obtain ⟨t₁, ht₁, e₁⟩ := G.dwn s _ hm0 (min R (κ s (T/2)) - 1) (by linarith [min_le_right R (κ s (T/2))])
  refine ⟨t₁, ht₁, fun t ht => hR _ ?_⟩
  have := G.km s ⟨ht.1, ht.2.trans ht₁.2⟩ ht₁ ht.2
  rw [e₁] at this; linarith [min_le_left R (κ s (T/2))]

/-- **The data near the target with a smaller time.** -/
theorem shrink (G : Grm u Z X a c m b T T' κ) (hb : b' ≤ b) (h0 : 0 < T₀) : ∃ T₁ ∈ Ioc 0 T₀, T₁ ≤ T ∧ Grm u Z X a c m b' T₁ T' κ := by
  have h := fun s => down_time G s (b' - 1)
  choose t ht hd using h
  refine ⟨min (min T₀ T) (min (t .left) (t .right)), ⟨lt_min (lt_min h0 G.T0) (lt_min (ht _).1 (ht _).1), (min_le_left _ _).trans (min_le_left _ _)⟩,
    (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  refine ⟨G.hu, G.occ, G.pr, fun ζ hζ => G.om ζ (hζ.trans_le hb), lt_min (lt_min h0 G.T0) (lt_min (ht _).1 (ht _).1),
    ((min_le_left _ _).trans (min_le_right _ _)).trans G.TT, G.T1, G.run, G.km, fun s r hr => hd s r ⟨hr.1, hr.2.trans_le ?_⟩,
    fun s x hx => G.sur s x (hx.trans_le hb), G.dwn, G.fra, G.frc⟩
  refine (min_le_right _ _).trans ?_
  cases s
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem disk_strip (hC : C ∈ Z.disks) : ∃ f, Z.fits C f := by
  obtain ⟨f, hf, hfb⟩ := hC.2.2.2
  exact ⟨f, hf, hfb⟩

/-- **The chambers near the target have small preimages.** -/
theorem early_small (hu : u ∈ H) (hΘ : Up Θ) (h0 : Θ (pt 0) = pt 0) (hδ : 0 < δ) : ∃ B, ∀ ζ : ℂ, ζ.re < B → ∀ q ∈ closure half, Θ q = Fi u ζ → ∃ z : ℂ, q = pt z ∧ ‖z‖ < δ := by
  have hk : IsCompact (closure half \ pt '' ball (0:ℂ) δ) := isClosed_closure.isCompact.diff (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)
  have hc : IsClosed (Θ '' (closure half \ pt '' ball (0:ℂ) δ)) := (hk.image_of_continuousOn (hΘ.cont.mono fun _ h => h.1)).isClosed
  have hn : pt 0 ∉ Θ '' (closure half \ pt '' ball (0:ℂ) δ) := by
    rintro ⟨x, hx, e⟩
    have := hΘ.inj hx.1 N17_2Chart.pt_zero_mem (e.trans h0.symm)
    exact hx.2 ⟨0, mem_ball_self hδ, this.symm⟩
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (hc.isOpen_compl.mem_nhds hn))
  obtain ⟨B, hB⟩ := mm_small hu hε
  refine ⟨B, fun ζ hζ q hq e => ?_⟩
  by_contra hd
  refine h1 (mem_ball_zero_iff.2 (hB ζ hζ).2) ⟨q, ⟨hq, ?_⟩, e⟩
  rintro ⟨w, hw, e'⟩
  exact hd ⟨w, e'.symm, mem_ball_zero_iff.1 hw⟩

/-- **A free point of the line near the target** is in an early chamber. -/
theorem free_in (G : Grm u Z X a c m b T T' κ) (hX : X.finish = pt 0) (M : Mid a c ϑ) (R₀ : ℝ) : ∃ R < R₀, (∀ r ≤ R, ϑ r ∈ Om u) ∧ ∀ r ≤ R, ϑ r ∉ range a.pos →
    ϑ r ∉ range c.pos → ∃ C l e, Erl Z C T l e ∧ Fi u (ϑ r) ∈ C.U := by
  obtain ⟨Q, hQ⟩ := (M.lk.lo.eventually_lt_atBot b).exists_forall_of_atBot
  obtain ⟨B, hB⟩ := low_part M.lk (min Q R₀)
  obtain ⟨x, τ, hx, hτ⟩ := G.early hX B
  obtain ⟨h1, h2⟩ := G.meet hx
  obtain ⟨R, hR⟩ := G.at_con M h2
  have hRl := hB R (by rw [hR]; exact hτ)
  refine ⟨R, hRl.trans_le (min_le_right _ _), fun r hr => G.om _ (hQ r (hr.trans (hRl.le.trans (min_le_left _ _)))), fun r hr n1 n2 => ?_⟩
  obtain ⟨C, l, e, -, E, h5⟩ := G.before_pt M hx hR hr fun h => n1 h.1
  refine ⟨C, l, e, E, ?_⟩
  obtain ⟨f, hf⟩ := disk_strip E.disk
  have H := G.pr
  obtain ⟨j, hj, hd⟩ := G.lens E hf
  have hC := G.cel E hf hj hd
  rw [InteractingSLE.WangWu.closure_jordanIn (hC.cell.jordan H.la H.lc)] at h5
  rcases h5 with h5 | ⟨y, hy, e⟩ | ⟨y, hy, e⟩
  · have h6 : packed (ϑ r) ∈ j.room := by rw [hC.room]; exact ⟨_, h5, rfl⟩
    obtain ⟨v, hv, ev⟩ := h6
    have h7 : v = ϑ r := N29_5Fin.pk_injective (OnePoint.coe_injective ev)
    rw [h7, hd] at hv
    obtain ⟨w, hw, e'⟩ := hv
    obtain ⟨g1, g2, g3, -⟩ := G.chr E.disk hf hw
    show pt (Mm u (ϑ r)) ∈ C.U
    rw [← e', show Mm u (Lc u f w) = localCoord f w from (mm_lg G.hu g1).2]; exact g3
  · exact absurd (congrArg pt e.symm) (ne_line n1 (hC.cell.sIcc hy))
  · exact absurd (congrArg pt e.symm) (ne_line n2 (hC.cell.tIcc hy))

end IGBlueprint.Lib.N69_4Fin
