import IGBlueprint.Lib.N47_4FinDat
import IGBlueprint.Lib.N47_4FinCan
import IGBlueprint.Lib.N47_4FinAsm
import IGBlueprint.Lib.N47_2Fin

/-!
# Node 47.4: the band of a candidate

`cnd_ae`: almost surely the banks of an available candidate form a round band with good cells. `Cnd.ot_sub`: the cells are images of points off the
walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (Stp Gx)
open IGBlueprint.Lib.N47_2Fin (gaps)

variable {K : ℝ} {w : Word} {u : ℂ} {d : Candidate} {g : HField}

/-- The band of a candidate. -/
structure Cnd (K : ℝ) (w : Word) (u : ℂ) (d : Candidate) (g : HField) : Prop where
  stp : ∃ l, Stp d u (d.slit K w g).state.chart (d.slit K w g).state.past (d.walks K w g) ((tipChord (d.slit K w g) K).map exchange) l
  rnd : Rnd K u (d.banks K w u g) (cut d K w u g) (d.tip K w u g)
  good : ∀ C ∈ (d.banks K w u g).disks, ∃ R : RoundCell, R.valid K w u (d.banks K w u g) C ∧ Strong R u (d.banks K w u g)
  comp : comparison d K w u g

theorem cnd_ae (hM : MeetStep) (h42 : Open42_2) (hK : 8 ≤ K) (hw : w.branching K) (hu : u ∈ H) (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, d.available K w g → Cnd K w u d g := by
  have hK4 : 4 < K := by linarith
  have h5 := N47_2Fin.word_facts h42 N47_2Fin.slitStep N47_2Fin.walkStep N47_2Fin.fillStep N47_2Fin.bandStep N47_2Fin.placeStep hK4 hw hu hd
  filter_upwards [stp_ae h42 hK4 hw hu hd, h5, cand_strong h42 hK4 hw hu hd, hM K w u d hK hw hu hd, N47_2Fin.slitStep K w d hK4 hw hd]
    with g a1 a2 a3 a4 a5 ha
  obtain ⟨l, h1, -⟩ := a1 ha
  obtain ⟨b1, b2⟩ := a2 ha
  have hdc : d.tip K w u g ∈ disc := by
    have h2 : d.tip K w u g ∈ (d.banks K w u g).contacts ∩ disc := by rw [a4 ha]; rfl
    exact h2.2
  refine ⟨⟨l, h1⟩, ⟨⟨b1.2.2.1, N47_3Fin.cut_finish hu hd (a5 ha) b1, hdc, a4 ha⟩, hu, b2⟩, fun C hC => ?_, b1⟩
  obtain ⟨-, ⟨R, hR⟩, h3⟩ := a3 ha C hC
  exact ⟨R, hR, h3 R hR⟩

/-- **The cells of a candidate are images of points off the walks.** -/
theorem Cnd.ot_sub (h : Cnd K w u d g) {ζ : ℂ} (hζ : ζ ∈ Ot u (d.banks K w u g)) :
    ∃ z ∈ H, ζ = Gx d (d.slit K w g).state.chart z ∧ ∀ s, pt z ∉ (d.walks K w g s).trace := by
  obtain ⟨l, hl⟩ := h.stp
  obtain ⟨C, hC, x, hx, e⟩ := mem_Ot.1 hζ
  have hC' : C ∈ (fun C : Chamber => C.image (d.place u ∘ (d.slit K w g).state.chart)) '' gaps (d.walks K w g) := by
    rw [← N47_2Fin.disks_eq (N47_2Fin.pre_map hl.pre hl.emb)]; exact hC
  obtain ⟨D, hD, rfl⟩ := hC'
  obtain ⟨y, hy, rfl⟩ := hx
  have h1 := N47_2Fin.gap_sub hD
  obtain ⟨z, hz, rfl⟩ := h1.1 hy
  refine ⟨z, hz, ?_, fun s hs => Set.disjoint_left.1 h1.2 hy (by cases s; exacts [Or.inl hs, Or.inr hs])⟩
  have h2 := hl.out_pt (z := z) (subset_closure hz)
  exact (OnePoint.coe_injective (h2.symm.trans e)).symm

end IGBlueprint.Lib.N47_4Fin
