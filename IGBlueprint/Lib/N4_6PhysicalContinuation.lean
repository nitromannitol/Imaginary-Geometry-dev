import IGBlueprint.Lib.N4_6PhysicalRun
import IGBlueprint.Lib.N4_6CommonPrefix
import IGBlueprint.Lib.N4_6StayComponent
import IGBlueprint.Lib.N4_6ForwardStrip

/-! A continuous observed continuation after a genuine landing stays in the
closure of the receiving component entered immediately after that landing.
Old trace intersections are excluded by simplicity, and later real contacts
are confined to the single cleared forward bank. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6PhysicalContinuation

open IGBlueprint IGBlueprint.Lib.N4_6PhysicalRun IGBlueprint.Lib.N4_6Component
open IGBlueprint.Lib.N4_6RationalWindow IGBlueprint.Lib.N4_6BankAccess
open IGBlueprint.Lib.N4_6StayComponent IGBlueprint.Lib.N4_6ClockAlive
open IGBlueprint.Lib.N4_6CommonPrefix IGBlueprint.Lib.N4_6PrefixGeom
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N2_8
open QuantumZipper (Hbar)

/-- In the observed rational window a later proper curve interval is confined
to the shared component closure, including its genuine forward contacts. The
initial boundary point need not itself admit a complete physical upper collar. -/
theorem continuation_in_receiving_domain {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r) {j : ℚ × ℚ}
    (hxO : realPt x ∈ rationalNeighborhood j)
    (hVeq : points C.inside ∩ pt ⁻¹' rationalNeighborhood j = rationalWindow j)
    (hbase : ∀ y : ℝ, realPt y ∈ rationalNeighborhood j → y ∈ Ioo C.l C.r)
    {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) (hl : 0 < a.life) (hs : SimpleStage a)
    {i : ℝ≥0} (hi : (i : ℝ≥0∞) < a.life) (hrec : NewRecord a s i) (hcontact : pt (a.η i) = A.f (realPt x))
    {b : ℝ} (hib : cl a i < b) (hb : b < 1)
    (hobs : ∀ τ ∈ Icc (cl a i) b, a.path.run τ ∈ A.neighborhood C ∧
      InverseOn A.f (closure (onSphere C.inside)) (a.path.run τ) ∈ rationalNeighborhood j)
    {p₀ : ℂ} :
    let O := rationalNeighborhood j
    let U := localOff (points C.inside ∩ pt ⁻¹' O) A (a.segment i)
    let L := connectedComponentIn U p₀
    (∀ y ∈ forward C s x, realPt y ∈ O → ∃ ε > 0, ball (y : ℂ) ε ∩ H ⊆ L) →
    (x : ℂ) ∈ closure L →
    (∃ t ∈ Ioc (cl a i) b, bankRun C A a.path t ∈ closure L) →
    MapsTo (bankRun C A a.path) (Icc (cl a i) b) (closure L) ∧
    MapsTo (bankRun C A a.path) (Ioc (cl a i) b)
      (L ∪ Complex.ofReal '' (forward C s x ∩ {y | realPt y ∈ O})) := by
  let O := rationalNeighborhood j
  let V := points C.inside ∩ pt ⁻¹' O
  let U := localOff V A (a.segment i)
  let L := connectedComponentIn U p₀
  dsimp only
  intro hcol hxL hentry
  let γ := bankRun C A a.path
  let J := forward C s x ∩ {y | realPt y ∈ O}
  have hL := clock_raw_pos_alive hg hW h0 hl
  have hci := cl_mem a i
  have hD : Icc (cl a i) b ⊆ unitInterval := fun r hr => ⟨hci.1.trans hr.1,hr.2.trans hb.le⟩
  have hγc := continuousOn_bankRun hC hA hD (fun r hr => (hobs r hr).1)
  have hVo : IsOpen V := C.inside.isOpen.inter ((rationalNeighborhood_open j).preimage OnePoint.continuous_coe)
  have hUo : IsOpen U := localOff_open hA hVo inter_subset_left _
  have hH (τ : ℝ) (hτ : τ ∈ Icc (cl a i) b) : γ τ ∈ Hbar := by
    have hh := (bankRun_spec hC hA (hobs τ hτ).1).2.1
    have hsub : onSphere C.inside ⊆ half := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨z,IGBlueprint.Lib.N4_1.inside_le_hWin hC hz,rfl⟩
    exact IGBlueprint.Lib.N1_1.mem_closure_half (closure_mono hsub hh)
  have hγO (τ : ℝ) (hτ : τ ∈ Icc (cl a i) b) : pt (γ τ) ∈ O := by
    rw [(bankRun_spec hC hA (hobs τ hτ).1).1]
    exact (hobs τ hτ).2
  have hγoff (τ : ℝ) (hτ : τ ∈ Ioc (cl a i) b) : A.f (pt (γ τ)) ∉ (a.segment i).trace := by
    rw [(bankRun_spec hC hA (hobs τ ⟨hτ.1.le,hτ.2⟩).1).2.2,segment_eq_part_alive hg hL,
      N15_1.trace_part a.path le_rfl hci.1 hci.2]
    rintro ⟨u,hu,he⟩
    have hinj := injOn_run_before_end hg hW h0 hl hs
    have he' := hinj ⟨hu.1,hu.2.trans_lt (hτ.1.trans (hτ.2.trans_lt hb))⟩
      ⟨hci.1.trans hτ.1.le,hτ.2.trans_lt hb⟩ he
    rw [he'] at hu
    exact hτ.1.not_ge hu.2
  have hdom (τ : ℝ) (hτ : τ ∈ Ioc (cl a i) b) : γ τ ∈ U ∪ Complex.ofReal '' J := by
    have hτ' : τ ∈ Icc (cl a i) b := ⟨hτ.1.le,hτ.2⟩
    have hH' : 0 ≤ (γ τ).im := hH τ hτ'
    rcases hH'.eq_or_lt with he | he
    · let y := (γ τ).re
      have hy : γ τ = (y : ℂ) := Complex.ext rfl (by simp [he.symm])
      have hyO : realPt y ∈ O := by rw [show realPt y = pt (γ τ) from congrArg pt hy.symm]; exact hγO τ hτ'
      have hAt : a.path.run τ = A.f (realPt y) := by
        rw [show realPt y = pt (γ τ) from congrArg pt hy.symm]
        exact (bankRun_spec hC hA (hobs τ hτ').1).2.2.symm
      exact Or.inr ⟨y,⟨⟨hbase y hyO,real_after_record hA hg hW h0 hl hs hi hrec hx (hbase y hyO) hcontact hτ.1 (hτ.2.trans_lt hb) hAt⟩,hyO⟩,hy.symm⟩
    · have hmem : γ τ ∈ rationalWindow j := by
        refine ⟨?_,he⟩
        obtain ⟨z,hz,he'⟩ := hγO τ hτ'
        exact OnePoint.coe_injective he' ▸ hz
      have hV : γ τ ∈ V := by
        change γ τ ∈ points C.inside ∩ pt ⁻¹' rationalNeighborhood j
        rwa [hVeq]
      exact Or.inl ⟨hV,hγoff τ hτ⟩
  have hS := stays_component hUo (fun y hy => hcol y hy.1 hy.2)
    (isPreconnected_Ioc.image γ (hγc.mono Ioc_subset_Icc_self))
    (image_subset_iff.2 (fun z hz => hH z ⟨hz.1.le,hz.2⟩))
    (image_subset_iff.2 hdom) (by obtain ⟨t,ht,htL⟩ := hentry; exact ⟨γ t,⟨t,ht,rfl⟩,htL⟩)
  refine ⟨?_,?_⟩
  swap
  · intro τ hτ
    rcases hdom τ hτ with hU | hJ
    · exact Or.inl (mem_component_of_mem_closure hUo (hS ⟨τ,hτ,rfl⟩) hU)
    · exact Or.inr hJ
  intro τ hτ
  rcases hτ.1.eq_or_lt with he | he
  · have htip : a.path.run (cl a i) = A.f (realPt x) := (run_cl_eq hg hL i).trans hcontact
    have hxK := IGBlueprint.Lib.N4_1.realPt_mem_closure hC (Ioo_subset_Icc_self hx)
    change γ τ ∈ closure L
    rw [← he]
    change value (InverseOn A.f (closure (onSphere C.inside)) (a.path.run (cl a i))) ∈ closure L
    rw [htip,IGBlueprint.Lib.N4_6ClearArc.inverse_left hA hxK]
    exact hxL
  · exact hS ⟨τ,⟨he,hτ.2⟩,rfl⟩

/-- The component closure conclusion of the receiving domain lemma. -/
theorem continuation_in_receiving_component {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r) {j : ℚ × ℚ}
    (hxO : realPt x ∈ rationalNeighborhood j)
    (hVeq : points C.inside ∩ pt ⁻¹' rationalNeighborhood j = rationalWindow j)
    (hbase : ∀ y : ℝ, realPt y ∈ rationalNeighborhood j → y ∈ Ioo C.l C.r)
    {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) (hl : 0 < a.life) (hs : SimpleStage a)
    {i : ℝ≥0} (hi : (i : ℝ≥0∞) < a.life) (hrec : NewRecord a s i) (hcontact : pt (a.η i) = A.f (realPt x))
    {b : ℝ} (hib : cl a i < b) (hb : b < 1)
    (hobs : ∀ τ ∈ Icc (cl a i) b, a.path.run τ ∈ A.neighborhood C ∧
      InverseOn A.f (closure (onSphere C.inside)) (a.path.run τ) ∈ rationalNeighborhood j)
    {p₀ : ℂ} :
    let O := rationalNeighborhood j
    let U := localOff (points C.inside ∩ pt ⁻¹' O) A (a.segment i)
    let L := connectedComponentIn U p₀
    (∀ y ∈ forward C s x, realPt y ∈ O → ∃ ε > 0, ball (y : ℂ) ε ∩ H ⊆ L) →
    (x : ℂ) ∈ closure L →
    (∃ t ∈ Ioc (cl a i) b, bankRun C A a.path t ∈ closure L) →
    MapsTo (bankRun C A a.path) (Icc (cl a i) b) (closure L) := by
  dsimp only
  intro hcol hxL hentry
  exact (continuation_in_receiving_domain hC hA hx hxO hVeq hbase hg hW h0 hl hs hi hrec hcontact hib hb hobs hcol hxL hentry).1

end IGBlueprint.Lib.N4_6PhysicalContinuation
