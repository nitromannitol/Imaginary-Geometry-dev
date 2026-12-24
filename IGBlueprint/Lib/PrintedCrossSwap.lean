import IGBlueprint.Lib.PrintedP4K5Germ
import IGBlueprint.Lib.N28_4FinBase

/-!
# Crossing is a symmetric relation

`pairedAt` and `crossPairs` are unchanged when the two passages are exchanged, with the two times
exchanged. Nothing is assumed about the passages: local arcs at the two times are part of
`pairedAt`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.PrintedIV

theorem pairedAt_swap {a b : Passage} {s t : ℝ} : a.pairedAt b s t ↔ b.pairedAt a t s :=
  ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩

/-- A piece of `a` ending at time `s` cannot lie on the line which straightens `b`, if `b`
switches sides of `a` there. -/
private theorem no_piece_on {a b : Passage} {s t u₀ : ℝ} {f g : Flattening} {e : Side}
    {Na I J : Set ℝ} {l r : ℝ} (hsw : f.switched e b t)
    (hreal : ∀ u ∈ Na, (f.F (a.pos u)).im = 0)
    (hφc : ContinuousOn (fun v => (g.F (b.pos v)).re) J)
    (hφm : StrictMonoOn (fun v => (g.F (b.pos v)).re) J)
    (hJ : J = Icc l r) (ht : t ∈ Ioo l r) (hb0 : g.F (b.pos t) = 0)
    (hgreal : ∀ v ∈ J, (g.F (b.pos v)).im = 0)
    (hac : ContinuousOn a.pos I) (hai : InjOn a.pos I) (hp : a.pos s = b.pos t)
    (hu₀ : u₀ ≠ s)
    (hP : ∀ u ∈ uIcc u₀ s, u ∈ Na ∧ u ∈ I ∧ (g.F (a.pos u)).im = 0 ∧
      (g.F (a.pos u)).re ∈ Ioo (g.F (b.pos l)).re (g.F (b.pos r)).re) : False := by
  subst hJ
  set φ : ℝ → ℝ := fun v => (g.F (b.pos v)).re with hφ
  set ψ : ℝ → ℝ := fun u => (g.F (a.pos u)).re with hψ
  have hlr : l ≤ r := (ht.1.trans ht.2).le
  have htm : t ∈ Icc l r := Ioo_subset_Icc_self ht
  have hφt : φ t = 0 := by simp [hφ, hb0]
  have hψs : ψ s = 0 := by simp [hψ, hp, hb0]
  have hψc : ContinuousOn ψ (uIcc u₀ s) :=
    Complex.continuous_re.comp_continuousOn
      (g.F.continuous.comp_continuousOn (hac.mono fun u hu => (hP u hu).2.1))
  have h0 := hP u₀ left_mem_uIcc
  obtain ⟨v₀, hv₀, hφv₀⟩ : ψ u₀ ∈ φ '' Icc l r :=
    intermediate_value_Icc hlr hφc (Ioo_subset_Icc_self h0.2.2.2)
  have hv₀t : v₀ ≠ t := by
    intro h
    have h1 : g.F (a.pos u₀) = g.F (a.pos s) := by
      refine Complex.ext ?_ ?_
      · show ψ u₀ = ψ s
        rw [hψs, ← hφv₀, h, hφt]
      · rw [h0.2.2.1, (hP s right_mem_uIcc).2.2.1]
    exact hu₀ (hai h0.2.1 (hP s right_mem_uIcc).2.1 (g.F.injective h1))
  -- every point of `b` between `v₀` and `t` is a point of this piece of `a`
  have hzero : ∀ v ∈ uIoo v₀ t, ∀ e' : Side, f.height e' b v = 0 := by
    intro v hv e'
    have hsub : uIcc v₀ t ⊆ Icc l r := uIcc_subset_Icc hv₀ htm
    have hvI : v ∈ Icc l r := hsub (Ioo_subset_Icc_self hv)
    have hφv : φ v ∈ uIcc (ψ u₀) (ψ s) := by
      rw [hψs, ← hφv₀, ← hφt]
      rcases hv₀t.lt_or_gt with h | h
      · rw [uIoo_of_lt h] at hv
        exact Icc_subset_uIcc ⟨(hφm hv₀ hvI hv.1).le, (hφm hvI htm hv.2).le⟩
      · rw [uIoo_of_gt h] at hv
        exact Icc_subset_uIcc' ⟨(hφm htm hvI hv.1).le, (hφm hvI hv₀ hv.2).le⟩
    obtain ⟨u, hu, hψu⟩ := intermediate_value_uIcc hψc hφv
    have h1 : g.F (a.pos u) = g.F (b.pos v) :=
      Complex.ext hψu (by rw [(hP u hu).2.2.1, hgreal v hvI])
    have h2 : (f.F (b.pos v)).im = 0 := by
      rw [← g.F.injective h1]
      exact hreal u (hP u hu).1
    simp [Flattening.height, h2]
  rcases hv₀t.lt_or_gt with h | h
  · have h1 : ∀ᶠ v in 𝓝[<] t, v ∈ uIoo v₀ t := by
      rw [uIoo_of_lt h]; exact Ioo_mem_nhdsLT h
    obtain ⟨v, h2, h3⟩ := (hsw.1.and_eventually h1).exists
    rw [hzero v h3] at h2
    exact lt_irrefl _ h2
  · have h1 : ∀ᶠ v in 𝓝[>] t, v ∈ uIoo v₀ t := by
      rw [uIoo_of_gt h]; exact Ioo_mem_nhdsGT h
    obtain ⟨v, h2, h3⟩ := (hsw.2.and_eventually h1).exists
    rw [hzero v h3] at h2
    exact lt_irrefl _ h2

/-- **A crossing of `b` through `a` is a crossing of `a` through `b`**, at the exchanged
times. -/
theorem mem_crossPairs_swap {a b : Passage} {s t : ℝ} (h : (s, t) ∈ a.crossPairs b) :
    (t, s) ∈ b.crossPairs a := by
  have h' := h
  obtain ⟨e, hpair, f, hf, hsw⟩ := h'
  have hpair' : a.pairedAt b s t := hpair
  obtain ⟨ha, hb, hp⟩ := hpair
  obtain ⟨g, hg⟩ := IGBlueprint.Lib.N28_4Fin.exists_flat (IGBlueprint.Lib.N28_2Fin.locArc_of hb)
  have hg' : g.straight b t := hg
  obtain ⟨-, -, Na, hNa, -, hreal⟩ := hf
  obtain ⟨-, hb0, Nb, hNb, hmono, hgreal⟩ := (show g.straight b t from hg)
  obtain ⟨da, hda, -, hac, hai, -⟩ := ha
  obtain ⟨db, hdb, -, hbc, -, -⟩ := hb
  dsimp only at *
  -- a short closed interval of `b`
  obtain ⟨η, hη, hsub⟩ : ∃ η > 0, Icc (t - η) (t + η) ⊆ Nb ∩ Ioo (t - db) (t + db) := by
    have h1 : Nb ∩ Ioo (t - db) (t + db) ∈ 𝓝 t :=
      inter_mem hNb (Ioo_mem_nhds (by linarith) (by linarith))
    obtain ⟨η, hη, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
    exact ⟨η, hη, by rwa [Real.closedBall_eq_Icc] at h2⟩
  have htI : t ∈ Ioo (t - η) (t + η) := ⟨by linarith, by linarith⟩
  have htm := Ioo_subset_Icc_self htI
  have ml : t - η ∈ Icc (t - η) (t + η) := ⟨le_rfl, by linarith⟩
  have mr : t + η ∈ Icc (t - η) (t + η) := ⟨by linarith, le_rfl⟩
  have hφm : StrictMonoOn (fun v => (g.F (b.pos v)).re) (Icc (t - η) (t + η)) :=
    hmono.mono fun v hv => (hsub hv).1
  have hφc : ContinuousOn (fun v => (g.F (b.pos v)).re) (Icc (t - η) (t + η)) :=
    Complex.continuous_re.comp_continuousOn (g.F.continuous.comp_continuousOn
      (hbc.mono fun v hv => Ioo_subset_Icc_self (hsub hv).2))
  have hlo : (g.F (b.pos (t - η))).re < 0 := by
    simpa [hb0] using hφm ml htm htI.1
  have hhi : 0 < (g.F (b.pos (t + η))).re := by
    simpa [hb0] using hφm htm mr htI.2
  -- near `s` the path `a` is in the chart interval
  have hev : ∀ᶠ u in 𝓝 s, u ∈ Na ∧ u ∈ Icc (s - da) (s + da) ∧
      (g.F (a.pos u)).re ∈ Ioo (g.F (b.pos (t - η))).re (g.F (b.pos (t + η))).re := by
    have hc : ContinuousAt a.pos s := hac.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    have h1 : ContinuousAt (fun u => (g.F (a.pos u)).re) s :=
      Complex.continuous_re.continuousAt.comp (g.F.continuous.continuousAt.comp hc)
    have h2 : (g.F (a.pos s)).re = 0 := by rw [hp, hb0, Complex.zero_re]
    filter_upwards [hNa, Icc_mem_nhds (show s - da < s by linarith) (show s < s + da by linarith),
      h1.eventually (Ioo_mem_nhds (h2.symm ▸ hlo) (h2.symm ▸ hhi))] with u u1 u2 u3
    exact ⟨u1, u2, u3⟩
  have hs0 : (g.F (a.pos s)).im = 0 := by rw [hp, hb0, Complex.zero_im]
  have key : ∀ u₀ : ℝ, u₀ ≠ s → (∀ u ∈ uIcc u₀ s, u ∈ Na ∧ u ∈ Icc (s - da) (s + da) ∧
      (g.F (a.pos u)).im = 0 ∧
      (g.F (a.pos u)).re ∈ Ioo (g.F (b.pos (t - η))).re (g.F (b.pos (t + η))).re) → False :=
    fun u₀ hu₀ hP => no_piece_on hsw hreal hφc hφm rfl htI hb0
      (fun v hv => hgreal v (hsub hv).1) hac hai hp hu₀ hP
  have hL : ∃ᶠ u in 𝓝[<] s, (g.F (a.pos u)).im ≠ 0 := by
    intro hc
    have h1 : ∀ᶠ u in 𝓝[≤] s, (g.F (a.pos u)).im = 0 := by
      rw [← nhdsLT_sup_nhdsWithin_singleton, eventually_sup, nhdsWithin_singleton]
      exact ⟨hc.mono fun u hu => not_not.1 hu, hs0⟩
    obtain ⟨c, hc', h2⟩ := mem_nhdsLE_iff_exists_Icc_subset.1
      ((hev.filter_mono nhdsWithin_le_nhds).and h1)
    refine key c (ne_of_lt hc') fun u hu => ?_
    rw [uIcc_of_le (le_of_lt hc')] at hu
    obtain ⟨⟨u1, u2, u3⟩, u4⟩ := h2 hu
    exact ⟨u1, u2, u4, u3⟩
  have hR : ∃ᶠ u in 𝓝[>] s, (g.F (a.pos u)).im ≠ 0 := by
    intro hc
    have h1 : ∀ᶠ u in 𝓝[≥] s, (g.F (a.pos u)).im = 0 := by
      rw [← nhdsGT_sup_nhdsWithin_singleton, eventually_sup, nhdsWithin_singleton]
      exact ⟨hc.mono fun u hu => not_not.1 hu, hs0⟩
    obtain ⟨c, hc', h2⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
      ((hev.filter_mono nhdsWithin_le_nhds).and h1)
    refine key c (ne_of_gt hc') fun u hu => ?_
    rw [uIcc_of_ge (le_of_lt hc')] at hu
    obtain ⟨⟨u1, u2, u3⟩, u4⟩ := h2 hu
    exact ⟨u1, u2, u4, u3⟩
  -- each half of `a` is off the line, and both sides are visited
  have side : ∀ {F : Filter ℝ}, (∃ᶠ u in F, (g.F (a.pos u)).im ≠ 0) →
      (∃ᶠ u in F, 0 < g.height .left a u) ∨ (∃ᶠ u in F, 0 < g.height .right a u) := by
    intro F hF
    rw [← frequently_or_distrib]
    refine hF.mono fun u hu => ?_
    rcases hu.lt_or_gt with h1 | h1 <;>
      simp [Flattening.height, Side.sign, h1]
  have germ : ∀ e' : Side,
      (∃ᶠ u in 𝓝[<] s, 0 < g.height e' a u) ∨ (∃ᶠ u in 𝓝[>] s, 0 < g.height e' a u) := by
    intro e'
    have h1 : ∃ᶠ u in 𝓝[≠] s, 0 < g.height e' a u := by
      have h2 := both_sides_of_crossPairs h hg' e'
      rw [frequently_nhdsWithin_iff]
      refine h2.mono fun u hu => ⟨hu, ?_⟩
      rintro rfl
      simp [Flattening.height, hs0] at hu
    rwa [← nhdsLT_sup_nhdsGT, frequently_sup] at h1
  obtain ⟨e', h1, h2⟩ : ∃ e' : Side, (∃ᶠ u in 𝓝[<] s, 0 < g.height e' a u) ∧
      (∃ᶠ u in 𝓝[>] s, 0 < g.height e'.opp a u) := by
    have l := side hL
    have r := side hR
    have p := germ .left
    have m := germ .right
    by_cases c : (∃ᶠ u in 𝓝[<] s, 0 < g.height .left a u) ∧
        (∃ᶠ u in 𝓝[>] s, 0 < g.height .right a u)
    · exact ⟨.left, c.1, c.2⟩
    · refine ⟨.right, ?_⟩
      show _ ∧ (∃ᶠ u in 𝓝[>] s, 0 < g.height .left a u)
      tauto
  exact ⟨e', pairedAt_swap.1 hpair', g, hg', h1, h2⟩

theorem mem_crossPairs_swap_iff {a b : Passage} {s t : ℝ} :
    (s, t) ∈ a.crossPairs b ↔ (t, s) ∈ b.crossPairs a :=
  ⟨mem_crossPairs_swap, mem_crossPairs_swap⟩

theorem crossPairs_swap (a b : Passage) : b.crossPairs a = Prod.swap ⁻¹' a.crossPairs b :=
  Set.ext fun _ => mem_crossPairs_swap_iff

end IGBlueprint.PrintedIV
