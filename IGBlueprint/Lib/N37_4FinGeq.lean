import IGBlueprint.Lib.N37_4FinGeqEnd
import IGBlueprint.Lib.N37_4FinGeqOpn

/-!
# Node 37.4: the geometric step

`geoStep : GeoStep`. The opening is chosen by `exists_opening`, the chart by `exists_frame`, then the widths, then a late rational time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (CapChart hat kcap)
open IGBlueprint.Lib.N27_3Fin (edgeS exists_gap)
open IGBlueprint.Lib.N28_2P3 (seat opn)

/-- **The geometric step.** -/
theorem geoStep : GeoStep := by
  intro q ρ v C e T S s₁ V Q N _ hρ hv hN hNI hs₁ _ hTV hMV hQ hQp hQ0 hQH hQN
  obtain ⟨r, E, c, hr, hc, s₂, hs₂, hopn⟩ := exists_opening (e := e) (T := T) hρ hv.cont hv.force
  obtain ⟨m, k, h, a, M, R, hmem, hh, ha, ha1, hM, hF⟩ := exists_frame hv hN hQ hQH hQN r hc
  have hmk : CapChart m 1 k := chFam_spec.2.1 _ hmem
  -- the widths
  obtain ⟨a₁, l1, l1'⟩ := exists_between ha1
  obtain ⟨a₂, l2, l2'⟩ := exists_between l1'
  obtain ⟨a₃, l3, l3'⟩ := exists_between l2'
  obtain ⟨a₄, l4, l4'⟩ := exists_between l3'
  have rh : (0 : ℝ) < h := by exact_mod_cast hh
  have ra : (0 : ℝ) < a := by exact_mod_cast ha
  have r1 : (a : ℝ) < a₁ := by exact_mod_cast l1
  have r2 : (a₁ : ℝ) < a₂ := by exact_mod_cast l2
  have r3 : (a₂ : ℝ) < a₃ := by exact_mod_cast l3
  have r4 : (a₃ : ℝ) < a₄ := by exact_mod_cast l4
  have r5 : (a₄ : ℝ) < 1 := by exact_mod_cast l4'
  have ra1 := ra.trans r1
  have ra2 := ra1.trans r2
  -- the constants
  obtain ⟨m₁, hm₁, hgap⟩ := exists_gap hmk rh ra le_rfl r1 (by linarith)
  obtain ⟨m₄, hm₄, hunif⟩ := near_unif hmk rh ra1 (by linarith) (half_pos hm₁)
  obtain ⟨n₁, hn₁, hcap₁⟩ := near_cap rh ra1 r2
  obtain ⟨n₂, hn₂, hcap₂⟩ := near_cap rh ra2 r3
  set μ : ℝ := min (min m₄ (1 - a₄)) (min n₁ n₂) with hμ
  have hμ0 : 0 < μ := lt_min (lt_min hm₄ (by linarith)) (lt_min hn₁ hn₂)
  have hμ1 : μ ≤ m₄ := (min_le_left _ _).trans (min_le_left _ _)
  have hμ2 : μ ≤ 1 - a₄ := (min_le_left _ _).trans (min_le_right _ _)
  have hμ3 : μ ≤ n₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hμ4 : μ ≤ n₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hε₀ : 0 < μ / 177 := by positivity
  have hεμ : 176 * (μ / 177) < μ := by linarith
  obtain ⟨ε', hε', hroot⟩ := root_cap hmk rh ra1 hε₀
  have hε : 0 < min M (m₁ / 2) := lt_min hM (half_pos hm₁)
  -- the time
  obtain ⟨s₃, hs₃, hlate⟩ := exists_late hv r R hε hε'
  obtain ⟨s, hs, hsT⟩ := exists_rat_btwn (max_lt hs₁ (max_lt hs₂ hs₃))
  have hs1 : s₁ < s := (le_max_left _ _).trans_lt hs
  have hs2 : s₂ < s := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hs
  have hs3 : s₃ < s := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hs
  have hL := hlate s ⟨hs3, hsT⟩
  obtain ⟨o1, o2, o3⟩ := hopn s ⟨hs2, hsT⟩
  have hg := hv.geoT
  have hMH : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  let i : Chx := ⟨s, r, E, m, k, h, a₁, a₂, a₃, a₄⟩
  have hi : i.Ok := ⟨hmem, hr, rh, ra1, r2, r3, r4, r5⟩
  have hp : ∀ w ∈ Hi, i.g w ≠ seat i.r := hF.pole
  have hsplit : ∀ z ∈ H, i.χ ρ e z ∈ localCoord v.f '' points N.middle.inside ∪ e.η '' Ioc (i.s : ℝ) T := fun z hz =>
    (chi_split (ρ := ρ) (i := i) hi hg hsT.le hp hv hF hMH hL (min_le_left _ _) hz).elim Or.inr fun h => Or.inl h.1
  have htail : ∀ y ∈ Ioc (i.s : ℝ) T, ∃ u ∈ kcap i.h i.a₁, ‖u‖ ≤ μ / 177 ∧ e.η y = i.χ ρ e u := fun y hy =>
    chi_tail (ρ := ρ) (i := i) hg hsT.le hL hroot hy
  refine ⟨i, hi, hs1, hsT, ⟨o1, o2, ⟨c, hc, o3, fun z hz => chart_small' hmk hF.small hz⟩, hp, fun z hz => ?_⟩, hsplit,
    fun y hy => (htail y hy).imp fun u hu => ⟨hu.1, hu.2.2⟩, fun b t hR hG => ?_⟩
  · rcases hz with h1 | h1
    · rcases hsplit z h1 with ⟨y, hy, h2⟩ | ⟨y, hy, h2⟩
      · rw [← h2]; exact hMV hy
      · rw [← h2]; exact hTV (mem_insert_of_mem _ ⟨y, hy.2, rfl⟩)
    · exact hTV (insert_subset_insert (image_mono (Iic_subset_Iic.2 hsT.le)) (chi_real (ρ := ρ) (i := i) hi hg hsT.le (Or.inr h1) h1.1))
  · obtain ⟨τ, β, t1, t2, t3, t4⟩ := goes_tau (ρ := ρ) (i := i) hv hN hNI hi hQp hQ0 hQH hF hsT hL (min_le_left _ _) (min_le_right _ _) hgap hunif
      hroot hε₀ (hεμ.trans_le hμ1) (hεμ.trans_le hμ2) hR hG
    obtain ⟨k1, -, -⟩ := goes_small (ρ := ρ) (i := i) hi hg hsT hp htail hG
    have hun : ∀ z ∈ H, ‖b.unzip t z - z‖ < μ ∧ b.unzip t z ∈ H := fun z hz => by
      have h1 := unzip_near hR hG.pos hG.live hε₀ (fun s hs => (k1 s hs).1) (fun s hs => (k1 s hs).2.1) hz
      exact ⟨h1.1.trans_lt hεμ, h1.2.1⟩
    exact ⟨τ, β, t1, t2, t3, t4, fun z hz => hcap₁ z hz.1 _ (hun z hz.2).2 ((hun z hz.2).1.trans_le hμ3),
      fun z hz => hcap₂ z (subset_closure hz) _ (hun z hz.1).2 ((hun z hz.1).1.trans_le hμ4)⟩

end IGBlueprint.Lib.N37_4Fin
