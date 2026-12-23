import IGBlueprint.Lib.N50_2FinZRcu

/-!
# Node 50.2, step `LastStep`: the lens structure of a realization with a clock

`Rcu.pre`: the path `S` has the lens structure `Pre`; the clock of each lens is the clock of the realization. The proof is that of `Rlu.pre`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N48_4Fin IGBlueprint.Lib.N48_4Fin.Blk
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N36_2Fin (vis Lev rm rm_open Sv Past Prj exists_cell isClosed_past)
open IGBlueprint.Lib.N28_4Fin (Nice)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl Gap Cell.free
open InteractingSLE.WangWu (jordanIn jordanOut)

local notation "I" => unitInterval

namespace Rcu

variable {k : ℝ} {e e' : ℂ → PlaneRay} {D : Set ℂ} {c : Contour} {u : ℂ} {A P : Passage} {α : ℝ → ℝ} {S : ℝ → ℂ}
  (H : Rcu k e e' D c u A P α S) {T : Set Lens} {B a : Lens → Curve} {θ : Lens → I → ℝ} {Q : Lens → ℝ → ℝ}
include H

/-- **The lens structure of the inverted ray.** -/
theorem pre (L : Lnu c u A P T B a θ Q) : ∃ φ, Pre A P T B φ S ∧
    ∀ l ∈ T, ∀ r (hr : r ∈ Icc (0:ℝ) 1), φ l (Q l r) = α (θ l ⟨r, hr⟩) := by
  have hs := H.str
  have hcη : Continuous (trc c u).η := H.F.area.1.1.sub continuous_const
  obtain ⟨d, hd, hP⟩ := H.alt
  obtain ⟨s₀, s₁, t₀, t₁, hC, -, -⟩ := exists_wal hs L.inc L.all L.one
  have hB := L.blk
  have hG : ∀ l ∈ T, points l.dom ⊆ upSet A.pos ∩ downSet P.pos := fun l hl => by
    obtain ⟨z, -, e⟩ := (L.inc l hl).2.1
    rw [e]; exact connectedComponentIn_subset _ _
  have hDo : ∀ l ∈ T, Door (trc c u) (l.chartAt 0 ∘ exchange) (θ l) := fun l hl =>
    door_at H.W H.dy H.F H.hv hd hs H.hA hP (L.inc l hl).1 (L.cpt l hl) (hG l hl) (hC l hl) (hB l hl).cont fun t ht h =>
      (hB l hl).ran t (by rw [trc_through]; exact ht) h
  have hph : ∀ l : Lens, ∃ φ : ℝ → ℝ, l ∈ T → StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧
      φ '' Icc 0 1 = Icc (α (θ l 0)) (α (θ l 1)) ∧
      (∀ v ∈ Icc (0:ℝ) 1, (l.chartAt 0 ∘ exchange) ((B l).run v) = pt (Complex.exp (S (φ v)))) ∧
      ∀ r (hr : r ∈ Icc (0:ℝ) 1), φ (Q l r) = α (θ l ⟨r, hr⟩) := fun l => by
    by_cases hl : l ∈ T
    · obtain ⟨φ, h⟩ := path_clk (hB l hl) (L.cho l hl) (hDo l hl) H.lvl H.conv H.path
      exact ⟨φ, fun _ => h⟩
    · exact ⟨id, fun h => absurd h hl⟩
  choose φ hφ using hph
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hle : ∀ l ∈ T, α (θ l 0) ≤ α (θ l 1) := fun l hl =>
    H.lvl.mono (mem_Iio.2 ((hB l hl).lt 0)) (mem_Iio.2 ((hB l hl).lt 1)) ((hB l hl).mono.monotone zero_le_one)
  have h0 : ∀ l ∈ T, φ l 0 = α (θ l 0) := fun l hl => by
    obtain ⟨h1, -, h3, -⟩ := hφ l hl
    refine le_antisymm ?_ (h3 ▸ mem_image_of_mem _ i0).1
    obtain ⟨v, hv, e⟩ := h3.superset ⟨le_rfl, hle l hl⟩
    rw [← e]; exact h1.monotoneOn i0 hv hv.1
  have h1 : ∀ l ∈ T, φ l 1 = α (θ l 1) := fun l hl => by
    obtain ⟨h1, -, h3, -⟩ := hφ l hl
    refine le_antisymm (h3 ▸ mem_image_of_mem _ i1).2 ?_
    obtain ⟨v, hv, e⟩ := h3.superset ⟨hle l hl, le_rfl⟩
    rw [← e]; exact h1.monotoneOn hv i1 hv.2
  have hop : ∀ l ∈ T, φ l '' Ioo 0 1 = Ioo (φ l 0) (φ l 1) := fun l hl => by
    refine Subset.antisymm ?_ (intermediate_value_Ioo zero_le_one (hφ l hl).2.1)
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨(hφ l hl).1 i0 (Ioo_subset_Icc_self hv) hv.1, (hφ l hl).1 (Ioo_subset_Icc_self hv) i1 hv.2⟩
  have hA : ∀ {r r'}, r ≤ r' → r' < (trc c u).through 0 → α r ≤ α r' := fun h h' => H.lvl.mono (mem_Iio.2 (h.trans_lt h')) (mem_Iio.2 h') h
  refine ⟨φ, ⟨⟨hs, L.inc, L.all, L.one, L.cpt, H.cont, H.bot, H.top, fun l hl => (hφ l hl).1, fun l hl => (hφ l hl).2.1, ?_, ?_, L.chd⟩, ?_, ?_⟩, fun l hl => (hφ l hl).2.2.2.2⟩
  · intro s t hst
    obtain ⟨t₁, t₂, h2, h3, h4⟩ := H.between hst
    obtain ⟨l, hl, r, hr, hrC⟩ := H.exists_in L.all h2 h3.le
    obtain ⟨v, rfl⟩ := (hB l hl).ran r (hr.2.trans h3).le hrC
    have h5 := h4 _ hr
    have h6 : φ l 0 ≤ α (θ l v) := h0 l hl ▸ hA ((hB l hl).mono.monotone v.2.1) ((hB l hl).lt v)
    have h7 : α (θ l v) ≤ φ l 1 := h1 l hl ▸ hA ((hB l hl).mono.monotone v.2.2) ((hB l hl).lt 1)
    have h8 : φ l 0 < φ l 1 := (hφ l hl).1 i0 i1 zero_lt_one
    obtain ⟨y, y1, y2⟩ := exists_between (max_lt (lt_min hst (h5.1.trans_le h7)) (lt_min (h6.trans_lt h5.2) h8) :
      max s (φ l 0) < min t (φ l 1))
    exact ⟨l, hl, y, ⟨(le_max_left _ _).trans_lt y1, y2.trans_le (min_le_left _ _)⟩,
      (hop l hl).superset ⟨(le_max_right _ _).trans_lt y1, y2.trans_le (min_le_right _ _)⟩⟩
  · rintro l hl l' hl' ⟨y, hy, hy'⟩
    by_contra hne
    rw [hop l hl] at hy
    rw [hop l' hl'] at hy'
    rcases (hB l hl).sep (hB l' hl') hcη (H.disj L.inc L.one hl hl' hne) with h | h
    · have := hA h ((hB l' hl').lt 0)
      rw [← h1 l hl, ← h0 l' hl'] at this
      linarith [hy.2, hy'.1]
    · have := hA h ((hB l hl).lt 0)
      rw [← h1 l' hl', ← h0 l hl] at this
      linarith [hy.1, hy'.2]
  · intro l hl v hv
    have e1 := (hφ l hl).2.2.2.1 v hv
    have hx : exchange ((B l).run v) ∈ closure half := exch_closure ((L.chd l hl).sub ⟨v, hv, rfl⟩)
    obtain ⟨e2, -⟩ := lens_point (L.inc l hl).1 (L.cpt l hl) hx
    have e3 : (l.chartAt 0 ∘ exchange) ((B l).run v) = pt (Complex.exp (N48_4Fin.lp B l v)) := by
      show translate 0 (expPacked (l.chart (exchange ((B l).run v)))) = _
      rw [← e2, packed_eq, N34_5FinPrj.expPacked_pk]
      show pt (_ + 0) = _
      rw [add_zero]; rfl
    rw [e3] at e1
    exact (OnePoint.coe_injective e1).symm
  · intro l hl l' hl' s₀ s₁ t₀ t₁ s₀' s₁' t₀' t₁' Z Z' hss
    have hd1 := Z.dom_eq hs
    have hd2 := Z'.dom_eq hs
    have hne : l ≠ l' := by
      rintro rfl
      have := (hs.cof_uniq Z Z'.cell hd2).1
      linarith [Z.cell.slt]
    have hb : Bornology.IsBounded (points l'.dom) := (L.cpt l' hl').isBounded.subset subset_closure
    have b1 := hB l hl
    have b2 := hB l' hl'
    have b3 := H.disj L.inc L.one hl hl' hne
    rw [hd1] at b1
    rw [hd2] at b2 hb
    rw [hd1, hd2] at b3
    have h2 := seq_lv H.W H.dy H.F H.hv hd hs H.hA hP Z.cell Z'.cell hss hb b3 b1 b2 (L.cho l' hl') (hDo l' hl') H.lvl H.conv
    rw [h1 l' hl', h0 l hl]
    exact hA h2 ((hB l hl).lt 0)


end Rcu

end IGBlueprint.Lib.N50_2Fin.LastZ
