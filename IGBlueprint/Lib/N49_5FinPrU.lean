import IGBlueprint.Lib.N49_5FinPrD
import IGBlueprint.Lib.N57_2FinGoo
import IGBlueprint.Lib.N47_2FinLawDrw
import IGBlueprint.Lib.N47_2FinLawInh
import IGBlueprint.Lib.N47_2FinLawWrd

/-!
# Node 49.5, `ProdStep`: the law of a cell

`Gk μ D Y`: under `μ` the field of the cell has the law of its word and the curve `Y` is drawn in its chart. `Gk.same`: it does not depend on the valid chart.
`Tr.good`: it goes from the near target to the fixed one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

variable {K : ℝ} {w w' : Word} {u v : ℂ} {η ρ : ℝ} {Z Z' : BankPair} {C : Chamber} {d D D' : RoundCell} {μ : Measure HField} {Y : HField → Curve}

/-- The law of the field in a cell. -/
def Jd (K : ℝ) (D : RoundCell) : Measure HField := (D.b.innerWord K).field K

/-- The path in the half-plane which the field in a cell draws. -/
def Gr (K : ℝ) (D : RoundCell) (h : HField) : Curve := jointGraph ((K, D.b.innerWord K), h)

/-- The law of a cell. -/
structure Gk (K : ℝ) (μ : Measure HField) (D : RoundCell) (u : ℂ) (Y : HField → Curve) : Prop where
  law : HasLawOn μ (D.coverField K u) (Jd K D)
  chord : ∀ᵐ g ∂μ, Y g = (Gr K D (D.coverField K u g)).map (D.f ∘ exchange)

/-- Reading the data back from the word. -/
theorem outer_inner (hK : 0 < K) {b : Steps} (hb : b.valid) (hv : (b.innerWord K).ordered) {x : ℝ} (h0 : x ≠ 0) (h1 : x ∉ b.changes)
    (h2 : x ∉ ((b.innerWord K).outerSteps K).changes) : ((b.innerWord K).outerSteps K).value x = b.value x := by
  obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := N9_3Fin.sign_pos_or h0
  exact N47_2FinLaw.outer_of_cum hK hv hs h2 (N47_2FinLaw.inner_cum hK hb hs (ret_off h0 h1))

/-- Two step functions which agree off a countable set agree at all unmarked points. -/
theorem step_eq {b b' : Steps} (hb : b.valid) (hb' : b'.valid) {N : Set ℝ} (hN : N.Countable) (h : ∀ x ∉ N, b.value x = b'.value x)
    {x : ℝ} (h1 : x ∉ b.changes) (h2 : x ∉ b'.changes) : b.value x = b'.value x := by
  have ho : IsOpen ((b.changes : Set ℝ) ∪ b'.changes)ᶜ := (b.changes.finite_toSet.union b'.changes.finite_toSet).isClosed.isOpen_compl
  obtain ⟨ε, he, hball⟩ := Metric.isOpen_iff.1 ho x (by simp [h1, h2])
  obtain ⟨y, hy, hyN⟩ := (hN.dense_compl ℝ).exists_mem_open Metric.isOpen_ball ⟨x, Metric.mem_ball_self he⟩
  have hc : IsPreconnected (Metric.ball x ε) := (convex_ball x ε).isPreconnected
  have d1 : Disjoint (Metric.ball x ε) (b.changes : Set ℝ) := disjoint_left.2 fun z hz hz' => hball hz (Or.inl hz')
  have d2 : Disjoint (Metric.ball x ε) (b'.changes : Set ℝ) := disjoint_left.2 fun z hz hz' => hball hz (Or.inr hz')
  rw [N47_2FinLaw.valid_const hb hc d1 _ (Metric.mem_ball_self he) _ hyN, N47_2FinLaw.valid_const hb' hc d2 _ (Metric.mem_ball_self he) _ hyN, h y hy]

/-- **Two inherited data of one chart agree.** -/
theorem inh_eq (hf : ∀ x : ℝ, D.chart u (realPt x) = D'.chart u (realPt x)) (hcl : {x : ℝ | D.chart u (realPt x) = pole}.Countable)
    (h : D.inherits K w u) (h' : D'.inherits K w u) {x : ℝ} (h1 : x ∉ D.b.changes) (h2 : x ∉ D'.b.changes) : D.b.value x = D'.b.value x := by
  have hg : D.genuine u = D'.genuine u := by unfold RoundCell.genuine; simp only [hf]
  refine step_eq h.1 h'.1 (N := {0} ∪ {x : ℝ | D.chart u (realPt x) = pole} ∪ (D.b.changes : Set ℝ) ∪ (D'.b.changes : Set ℝ))
    ((((countable_singleton 0).union hcl).union D.b.changes.countable_toSet).union D'.b.changes.countable_toSet) (fun x hx => ?_) h1 h2
  simp only [mem_union, mem_singleton_iff, mem_ofPred_eq, not_or] at hx
  obtain ⟨⟨⟨h0, hp⟩, h1⟩, h2⟩ := hx
  by_cases hx : x ∈ D.genuine u
  · have h3 : D.chart u (realPt x) ∈ frontier half := interior_subset (s := {x : ℝ | D.chart u (realPt x) ∈ frontier half}) hx
    obtain ⟨y, hy⟩ : ∃ y : ℝ, D.chart u (realPt x) = realPt y := by
      rcases N17_2Far.frontier_half_cases h3 with e | ⟨t, e⟩
      · exact absurd e hp
      · exact ⟨t, e⟩
    rw [(h.2.2.2.2.1 x hx y hy).2 h1, (h'.2.2.2.2.1 x (hg ▸ hx) y ((hf x).symm.trans hy)).2 h2]
  · obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := N9_3Fin.sign_pos_or h0
    rw [(h.2.2.2.2.2.1 s x hs h1 hx).1, (h'.2.2.2.2.2.1 s x hs h2 fun hh => hx (hg ▸ hh)).1]

theorem dil_one (x : Sph) : dilation 1 x = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => show pt _ = pt z; simp

/-- The laws of two inherited words of one chart agree. -/
theorem law_same (hK : 4 < K) (hb : D.b.valid) (hb' : D'.b.valid) (hl : (D.b.innerWord K).legal) (hl' : (D'.b.innerWord K).legal)
    (h : ∀ x, x ≠ 0 → x ∉ D.b.changes → x ∉ D'.b.changes → D.b.value x = D'.b.value x) :
    Jd K D' = Jd K D ∧ ∀ᵐ g ∂Jd K D', Gr K D' g = Gr K D g := by
  have hK0 : 0 < K := by linarith
  have hA : HasLawOn (Jd K D') (fun g => g) ((D'.b.innerWord K).field K) := ⟨aemeasurable_id, Measure.map_id⟩
  obtain ⟨k1, -, k3⟩ := N47_2FinLaw.graph_dil (ρ := 1) hK hb hl'.1 hl one_pos (fun x h0 h1 h2 => by
      rw [one_mul] at h2 ⊢
      refine step_eq (N47_2FinLaw.outer_valid K _) hb
        (N := {0} ∪ (((D'.b.innerWord K).outerSteps K).changes : Set ℝ) ∪ (D.b.changes : Set ℝ) ∪ (D'.b.changes : Set ℝ))
        ((((countable_singleton 0).union (Finset.countable_toSet _)).union (Finset.countable_toSet _)).union (Finset.countable_toSet _))
        (fun x hx => ?_) h2 h1
      simp only [mem_union, mem_singleton_iff, Finset.mem_coe, not_or] at hx
      obtain ⟨⟨⟨h0, h2⟩, h1⟩, h3⟩ := hx
      rw [outer_inner hK0 hb' hl'.1 h0 h3 h2, h x h0 h1 h3]) hA (F := fun g => g) (ae_of_all _ fun g => by
      have e : ∀ {a : ℝ} (ha : 0 < a), a = 1 → dilField ha g = g := fun ha h1 => by subst h1; exact N47_2FinLaw.dilField_one ha g
      exact (e _ inv_one).symm)
  refine ⟨Measure.map_id.symm.trans k1.2, k3.mono fun g hg => hg.2.trans ?_⟩
  exact N60_4Fin.map_self fun x _ => by rw [inv_one]; exact dil_one x

/-- **The law of a cell does not depend on the valid chart.** -/
theorem Gk.same (hK : 4 < K) (h : Gk K μ D u Y) (hu : u ∈ H) (hD : D.coverValid K w u Z C) (hD' : D'.coverValid K w u Z C) (hU : C.U ⊆ half)
    (hA : ∀ s, N57_2Fin.Arc0 (Z s)) (hC : C ∈ Z.disks) : Gk K μ D' u Y := by
  obtain ⟨e1, e2⟩ := N57_2Fin.cell_uniq hD hD' hU hA hC
  have i1 := hD.2.2.2.1
  have i2 := hD'.2.2.2.1
  have e3 : ∀ x : ℝ, (D.projected u).chart u (realPt x) = (D'.projected u).chart u (realPt x) := fun x =>
    congrArg (coverOut u) (e1 (frontier_subset_closure (realPt_front x)))
  obtain ⟨k1, k2⟩ := law_same (D := D') (D' := D) hK i2.1 i1.1 i2.2.1 i1.2.1 fun x _ h1 h2 =>
    (inh_eq e3 (N57_2Fin.chart_count hu hD.1.1.2 pole) i1 i2 h2 h1).symm
  have e4 : D.coverField K u = D'.coverField K u := funext e2
  refine ⟨by rw [← e4, ← k1]; exact h.law, ?_⟩
  rw [← h.law.2] at k2
  have k3 : ∀ᵐ g ∂Jd K D, (Gr K D g).trace ⊆ closure IGBlueprint.half := N47_2FinLaw.graph_half (by linarith) i1.2.1
  rw [← h.law.2] at k3
  filter_upwards [h.chord, ae_of_ae_map h.law.1 k2, ae_of_ae_map h.law.1 k3] with g a1 a2 a3
  rw [a1, ← e2, ← a2]
  exact N17_2Chart.map_congr a3 fun x hx => e1 (N17_2Raw.mapsTo_exchange hx)

/-- **The law of a cell goes from the near target to the fixed one.** -/
theorem Tr.good (h : Tr K w u v η ρ Z Z' C d) (hK : 4 < K) (hi : InjOn (coverDisk v) (C.image (mv u v)).U) (hG : Gk K μ d v Y)
    {Y' : HField → Curve} (hY : ∀ᵐ g ∂μ, Y' g = (Y g).map (mv v u)) : Gk K μ (trc u v ρ d) u Y' := by
  have hK0 : 0 < K := by linarith
  have i1 := h.val.2.2.2.1
  have i2 := (h.inh hK0)
  have hdb : (trc u v ρ d).b = dilS ρ d.b := rfl
  have hv : (d.b.innerWord K).ordered := i1.2.1.1
  obtain ⟨k1, k2, k3⟩ := N47_2FinLaw.graph_dil hK (b := (trc u v ρ d).b) i2.1 hv i2.2.1 h.pos (fun x h0 h1 h2 => by
      rw [outer_inner (b := d.b) hK0 i1.1 hv (mul_ne_zero h.pos.ne' h0) (fun hh => h1 ((mem_dilS h.pos).2 hh)) h2]; rfl)
    hG.law (F := fun g => (trc u v ρ d).coverField K u g) (ae_of_all _ fun g => h.field hi g)
  refine ⟨k1, ?_⟩
  have hE : MapsTo exchange (closure IGBlueprint.half) (closure IGBlueprint.half) := N17_2Raw.mapsTo_exchange
  have hEc := N17_2Rev.continuous_exchange
  have hdc : Continuous (dilation ρ⁻¹) := N17_2Rev.continuous_dilation (inv_pos.2 h.pos)
  have hdm : MapsTo (dilation ρ⁻¹) (closure IGBlueprint.half) (closure IGBlueprint.half) := N47_2FinLaw.dil_half (inv_pos.2 h.pos)
  filter_upwards [hY, hG.chord, k3] with g a1 a2 a3
  have a4 : Gr K d (d.coverField K v g) = (Gr K (trc u v ρ d) ((trc u v ρ d).coverField K u g)).map (dilation ρ⁻¹) := a3.2
  have a5 : (Gr K (trc u v ρ d) ((trc u v ρ d).coverField K u g)).trace ⊆ closure IGBlueprint.half := a3.1
  rw [a1, a2, a4]
  generalize Gr K (trc u v ρ d) ((trc u v ρ d).coverField K u g) = A at a5
  have hdf : ContinuousOn d.f (closure IGBlueprint.half) := h.strip'.1.1.2
  have hcl : MapsTo d.f (closure IGBlueprint.half) (closure (C.image (mv u v)).U) := fun x hx => by
    rw [(N38_1Fin.frontier_strip h.strip').2.1]; exact ⟨_, hx, rfl⟩
  have hmv : ContinuousOn (mv v u) (closure (C.image (mv u v)).U) := (mv_cont h.cmp.hv h.back).mono h.back_reg
  have b1 : ContinuousOn (d.f ∘ exchange) (closure IGBlueprint.half) := hdf.comp hEc.continuousOn hE
  have b2 : MapsTo (dilation ρ⁻¹) A.trace (closure IGBlueprint.half) := fun x hx => hdm (a5 hx)
  rw [N60_4Fin.map_comp hdc.continuousOn (b1.mono b2.image_subset),
    N60_4Fin.map_comp (b1.comp hdc.continuousOn b2) (hmv.mono (by rintro _ ⟨x, hx, rfl⟩; exact hcl (hE (b2 hx))))]
  refine N17_2Chart.map_congr a5 fun x _ => ?_
  show mv v u (d.f (exchange (dilation ρ⁻¹ x))) = mv v u (d.f (dilation ρ (exchange x)))
  rw [N47_2FinLaw.exch_dil h.pos]

end IGBlueprint.Lib.N49_5Fin
