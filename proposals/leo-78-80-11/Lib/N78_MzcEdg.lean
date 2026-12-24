import IGBlueprint.Lib.N78_MzaEdg
import IGBlueprint.Lib.N79_1RulWtrDet
import IGBlueprint.Lib.N79_1RulLevCor
import IGBlueprint.Lib.N78_MuaTrp
import IGBlueprint.Lib.N78_MvaRef
import IGBlueprint.Lib.N78_MypTop

/-!
# Node 78.1, `cx_mass`, the lens step: the edge of the last chamber

`edge_seen`: the edge of the last chamber shows all heights of one open turn, which begins (or ends) at the end of the held crossing. `edge_inner`: all points of the edge but
finitely many are inside. `place_mono`: the height increases along the edge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mzc

open IGBlueprint IGBlueprint.Lib N29_1 N29_5Fin
open IGBlueprint.Lib.N79_1RulHld (Arm Side1 closure_pt)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1Rul (place chart_strip chart_inj chart_cont IsLast)
open IGBlueprint.Lib.N79_1RulWtr (edgeSet chart_onto)

attribute [-instance] IGBlueprint.curveTopology

variable {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber}

/-- The lower and the upper end of the turn. -/
def lowE (second : Bool) (a : ℝ) : ℝ := if second then a else a - fullTurn
def topE (second : Bool) (a : ℝ) : ℝ := if second then a + fullTurn else a

theorem low_top (second : Bool) (a : ℝ) : topE second a = lowE second a + fullTurn := by cases second <;> simp [topE, lowE]

theorem mem_edge (y : ℝ) : pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I) ∈ I.oneEdge := ⟨_, by simp, rfl⟩

theorem ioo_eq {a b c d : ℝ} (h1 : a < b) (h2 : c < d) (h : ∀ y, y ∈ Ioo a b ↔ y ∈ Ioo c d) : a = c ∧ b = d := by
  have e : Ioo a b = Ioo c d := Set.ext h
  exact ⟨by rw [← csInf_Ioo h1, e, csInf_Ioo h2], by rw [← csSup_Ioo h1, e, csSup_Ioo h2]⟩

/-- **The edge of the last chamber shows one open turn.** -/
theorem edge_seen (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) (hl : (closure D.U ∩ I.oneEdge).Nonempty) {y : ℝ}
    (hy : y ∈ Ioo (lowE second (value A.finish).im) (topE second (value A.finish).im)) (hp : D.leave ≠ pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I)) :
    ∃ t : ℝ, D.chart (realPt t) = pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I) := by
  obtain ⟨-, -, ⟨a, P⟩, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := N78_Mhd.exists_seat hI o
  have hL := N78_Mhd.last_of S.stage hD hl
  have X := S.stage.frame.X
  obtain ⟨V, -, hVo, hE, hU, -⟩ := N79_1RulWtr.last_region S.stage hL
  have ha : (value A.finish).im = a := by
    rw [P.finish]
    show ((I.modulus : ℂ) + (a : ℂ) * Complex.I).im = a
    simp
  rw [ha] at hy
  have hT := N79_1Pos.turn_pos
  have hre : ∀ y : ℝ, ((I.modulus : ℂ) + (y : ℂ) * Complex.I).re = I.modulus := fun y => by simp
  have him : ∀ y : ℝ, ((I.modulus : ℂ) + (y : ℂ) * Complex.I).im = y := fun y => by simp
  have k1 : ∀ y : ℝ, (I.modulus : ℂ) + (y : ℂ) * Complex.I ∈ I.gap A second ↔ y ∈ Ioo Y Y' := fun y => by
    rw [S.stage.gap, (N79_1RulWtr.edge_gap (F := f) (K := g) (T₁ := 1) (T₂ := 1) ⟨X.D.proper, X.re, X.right⟩ ⟨X.D'.proper, X.re', X.right'⟩ (hre y)).1, him]
  have k2 : ∀ y : ℝ, (I.modulus : ℂ) + (y : ℂ) * Complex.I ∈ I.gap A second ↔ y ∈ Ioo (lowE second a) (topE second a) := fun y => by
    cases second
    · have hG : I.gap A false = Gap (ext (AnnularCut.liftShift A (-1))) (ext A) := by
        unfold Gap; rw [N79_1RulHld.up_congr (P.range_shift (-1))]; rfl
      rw [hG, (N79_1RulWtr.edge_gap (N78_Mza.side_ext (P.shift (-1))) (N78_Mza.side_ext P) (hre y)).1, him]
      simp [lowE, topE, sub_eq_add_neg]
    · have hG : I.gap A true = Gap (ext A) (ext (AnnularCut.liftShift A 1)) := by
        unfold Gap; rw [N79_1RulHld.down_congr (P.range_shift 1)]; rfl
      rw [hG, (N79_1RulWtr.edge_gap (N78_Mza.side_ext P) (N78_Mza.side_ext (P.shift 1)) (hre y)).1, him]
      simp [lowE, topE]
  have hy' : y ∈ Ioo Y Y' := (k1 y).1 ((k2 y).2 hy)
  have hcl : pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I) ∈ closure D.U := by
    rw [hU]
    refine closure_pt.2 (mem_closure_iff_nhdsWithin_neBot.2 ?_)
    have hmv : Tendsto (fun s : ℝ => (I.modulus : ℂ) + (y : ℂ) * Complex.I - (s : ℂ)) (𝓝[>] 0) (𝓝[V ∩ {z | z.re < I.modulus}] ((I.modulus : ℂ) + (y : ℂ) * Complex.I)) := by
      have hc : Tendsto (fun s : ℝ => (I.modulus : ℂ) + (y : ℂ) * Complex.I - (s : ℂ)) (𝓝[>] 0) (𝓝 ((I.modulus : ℂ) + (y : ℂ) * Complex.I)) := by
        have h0 : Continuous fun s : ℝ => (I.modulus : ℂ) + (y : ℂ) * Complex.I - (s : ℂ) := by fun_prop
        have := h0.tendsto 0
        simp only [Complex.ofReal_zero, sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine tendsto_nhdsWithin_iff.2 ⟨hc, ?_⟩
      filter_upwards [hc (hVo.mem_nhds (hE ⟨hre y, by rw [him]; exact hy'⟩)), self_mem_nhdsWithin] with s h1 h2
      have h2 : 0 < s := h2
      exact ⟨h1, by show (_ : ℂ).re < _; simp; exact h2⟩
    exact hmv.neBot
  rw [← chart_onto hD.2.1] at hcl
  obtain ⟨z, hz, ez⟩ := hcl
  rcases N78_Myp.cl_cases hz with h1 | rfl | ⟨t, rfl⟩
  · have h2 : D.chart z ∈ D.U := by rw [← (chart_strip hD.2.1).1.1.1.2.2.1.image_eq]; exact ⟨z, h1, rfl⟩
    rw [ez, hU] at h2
    obtain ⟨w, hw, hw'⟩ := h2
    have h3 : w.re < I.modulus := hw.2
    rw [OnePoint.coe_injective hw', hre] at h3
    exact absurd h3 (lt_irrefl _)
  · exact absurd ((chart_strip hD.2.1).1.2.2.symm.trans ez) hp
  · exact ⟨t, ez⟩

/-- **All points of the edge but two are inside the edge.** -/
theorem edge_inner (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) (hl : (closure D.U ∩ I.oneEdge).Nonempty) :
    ∃ E : Finset ℝ, ∀ t : ℝ, t ∉ E → D.chart (realPt t) ∈ I.oneEdge → ∃ s s' : ℝ, t ∈ Ioo s s' ∧ ∀ x ∈ Ioo s s', x ≠ 0 ∧ D.chart (realPt x) ∈ I.oneEdge := by
  obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := N78_Mhd.exists_seat hI o
  have hL := N78_Mhd.last_of S.stage hD hl
  obtain ⟨hc, h0, hr, hl', -⟩ := N79_1RulWtr.edge_set S.stage hL hD.2.1
  refine ⟨{sInf (edgeSet I D ∩ Ioi 0), sSup (edgeSet I D ∩ Iio 0)}, fun t ht h => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  have h : t ∈ edgeSet I D := h
  rcases lt_trichotomy t 0 with h1 | rfl | h1
  · have hb : BddAbove (edgeSet I D ∩ Iio 0) := ⟨0, fun x hx => le_of_lt hx.2⟩
    have h2 : t < sSup (edgeSet I D ∩ Iio 0) := lt_of_le_of_ne (le_csSup hb (show t ∈ edgeSet I D ∩ Iio 0 from ⟨h, h1⟩)) ht.2
    obtain ⟨u, hu, hu'⟩ := exists_lt_of_lt_csSup (s := edgeSet I D ∩ Iio 0) ⟨t, h, h1⟩ h2
    have hu0 : u < 0 := hu.2
    exact ⟨t - 1, u, ⟨by linarith, hu'⟩, fun x hx => ⟨by linarith [hx.2], hl' u hu.1 hu0 x hx.2.le⟩⟩
  · exact absurd h h0
  · have hb : BddBelow (edgeSet I D ∩ Ioi 0) := ⟨0, fun x hx => le_of_lt hx.2⟩
    have h2 : sInf (edgeSet I D ∩ Ioi 0) < t := lt_of_le_of_ne (csInf_le hb (show t ∈ edgeSet I D ∩ Ioi 0 from ⟨h, h1⟩)) (Ne.symm ht.1)
    obtain ⟨u, hu, hu'⟩ := exists_lt_of_csInf_lt (s := edgeSet I D ∩ Ioi 0) ⟨t, h, h1⟩ h2
    have hu0 : 0 < u := hu.2
    exact ⟨u, t + 1, ⟨hu', by linarith⟩, fun x hx => ⟨by linarith [hx.1], hr u hu.1 hu0 x hx.1.le⟩⟩

theorem in_strip (hD : D ∈ I.disks A second) : D.U ⊆ I.strip := fun x hx => by
  obtain ⟨y, -, h2⟩ := hD.1
  rw [h2] at hx
  exact (connectedComponentIn_subset _ _ hx).1

/-- **The height increases along the edge.** -/
theorem place_mono (hD : D ∈ I.disks A second) {s s' : ℝ} (h : ∀ x ∈ Ioo s s', D.chart (realPt x) ∈ I.oneEdge) : StrictMonoOn (place D) (Ioo s s') := by
  obtain ⟨d1, d2, d3⟩ := N78_Mua.disk_map hD.2.1 (in_strip hD)
  have hl : ∀ x ∈ Ioo s s', Tendsto (fun z => -Complex.I * (localCoord D.chart z - I.modulus)) (𝓝[H] (x : ℂ)) (𝓝 (place D x : ℂ)) := fun x hx => by
    have h1 := N78_Mua.disk_lim hD.2.1 (N79_1Rul.edge_place (h x hx))
    have h2 := (h1.sub_const (I.modulus : ℂ)).const_mul (-Complex.I)
    have e : -Complex.I * ((I.modulus : ℂ) + (place D x : ℂ) * Complex.I - I.modulus) = (place D x : ℂ) := by
      linear_combination -(place D x : ℂ) * Complex.I_mul_I
    rwa [e] at h2
  obtain ⟨m, m1, -, m3⟩ := N78_Mva.real_map (s := s) (t := s') (μ := fun z => -Complex.I * (localCoord D.chart z - I.modulus)) ((d1.sub_const _).const_mul _)
    (fun z hz => by
      have h1 : (localCoord D.chart z).re < I.modulus := (d3 z hz).2.2.2
      show 0 < (-Complex.I * (localCoord D.chart z - I.modulus)).im
      simp; exact h1)
    (fun z hz w hw e => d2 hz hw (sub_left_injective (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) e)))
    fun x hx => by
      have := (Complex.continuous_im.tendsto _).comp (hl x hx)
      rwa [Complex.ofReal_im] at this
  intro x hx x' hx' hlt
  have key : ∀ x ∈ Ioo s s', place D x = m x := fun x hx => by
    have := N78_Mva.bot_real' x
    exact Complex.ofReal_injective (tendsto_nhds_unique (hl x hx) ((m3 x hx).1.mono_right nhdsWithin_le_nhds))
  rw [key x hx, key x' hx']; exact m1 hx hx' hlt

end IGBlueprint.Lib.N78_Mzc
