import IGBlueprint.Lib.N25_1FinGreen
import IGBlueprint.Lib.N22_1FinExhaust
import IGBlueprint.Lib.N26_3FinStop
import IGBlueprint.Lib.N29_1

/-!
# Node 25.1: windows around a seed inside an open set

`exists_wins`: the component at a seed of an open set `O` is exhausted by windows which are
allowed for exits. `adm_off`: the complement of the closed window is admissible.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric LQGMetric.MarkovZB QuantumZipper

/-- Windows exhausting the component of `O` at the seed `z`, in centred coordinates. -/
structure Wins (O : Window) (z : ℂ) (W : ℕ → Window) : Prop where
  zero : ∀ k, (0 : ℂ) ∈ points (W k)
  conn : ∀ k, IsConnected (points (W k))
  cpt : ∀ k, IsCompact (closure (points (W k)))
  sub : ∀ k, ∀ w ∈ closure (points (W k)), w + z ∈ points O
  succ : ∀ k, closure (points (W k)) ⊆ points (W (k + 1))
  cover : ∀ K : Set ℂ, IsCompact K → IsConnected K → (0 : ℂ) ∈ K → (∀ w ∈ K, w + z ∈ points O) →
    ∃ k, K ⊆ points (W k)

theorem Wins.mono {O : Window} {z : ℂ} {W : ℕ → Window} (h : Wins O z W) :
    Monotone fun k => points (W k) :=
  monotone_nat_of_le_succ fun k => subset_closure.trans (h.succ k)

theorem exists_wins {O : Window} {z : ℂ} (hz : z ∈ points O) : ∃ W, Wins O z W := by
  let S : Set ℂ := {w | w + z ∈ points O}
  have hS : IsOpen S := O.isOpen.preimage (continuous_id.add continuous_const)
  have h0 : (0 : ℂ) ∈ S := by show 0 + z ∈ points O; rwa [zero_add]
  let C : Window := ⟨connectedComponentIn S 0, hS.connectedComponentIn⟩
  have hC0 : (0 : ℂ) ∈ points C := mem_connectedComponentIn h0
  have hCc : IsConnected (points C) := isConnected_connectedComponentIn_iff.2 h0
  have hCS : points C ⊆ S := connectedComponentIn_subset _ _
  obtain ⟨W, hW⟩ : ∃ W, Exhausts C W := by
    by_cases h : C = ⊤
    · rw [h]; exact ⟨_, N29_1.exhauster_top⟩
    · exact N22_1Fin.exists_exhausts hCc hC0 h
  have hmono := N22_1Fin.exhausts_mono hW
  refine ⟨W, fun k => (hW.1 k).1.1, fun k => (hW.1 k).1.2.1, fun k => (hW.1 k).1.2.2.1,
    fun k w hw => hCS ((hW.1 k).1.2.2.2 hw), fun k => (hW.1 k).2.2, fun K hK hKc hK0 hKO => ?_⟩
  have hKC : K ⊆ points C := hKc.isPreconnected.subset_connectedComponentIn hK0 hKO
  have hcov : K ⊆ ⋃ k, points (W k) := by rw [hW.2]; exact hKC
  exact hK.elim_directed_cover (fun k => points (W k)) (fun k => (W k).isOpen) hcov
    (directed_of_isDirected_le hmono)

/-- The closed window at its place. -/
def shut (z : ℂ) (W : Window) : Set ℂ := (fun w => w + z) '' closure (points W)

theorem isCompact_shut {z : ℂ} {W : Window} (h : IsCompact (closure (points W))) :
    IsCompact (shut z W) := h.image (continuous_id.add continuous_const)

theorem interior_shut {z : ℂ} {W : Window} (h0 : (0 : ℂ) ∈ points W) :
    (interior (shut z W)).Nonempty := by
  have ho : IsOpen ((fun w => w + z) '' points W) :=
    (Homeomorph.addRight z).isOpenMap _ W.isOpen
  exact ⟨0 + z, interior_mono (image_mono subset_closure)
    (ho.interior_eq.symm ▸ mem_image_of_mem _ h0)⟩

theorem mem_off_shut {U : Opens ℂ} {z : ℂ} {W : Window} {hT : IsClosed (shut z W)} {w : ℂ}
    (h : w + z ∈ (off U (shut z W) hT : Set ℂ)) : w + z ∈ (U : Set ℂ) ∧ w ∉ closure (points W) :=
  ⟨h.1, fun hw => h.2 ⟨w, hw, rfl⟩⟩

/-- The complement of a closed window is admissible. -/
theorem adm_off {U : Opens ℂ} {z : ℂ} {W : Window} (h0 : (0 : ℂ) ∈ points W)
    (hc : IsConnected (points W)) (hK : IsCompact (closure (points W))) :
    ZBAdmissible (off U (shut z W) (isCompact_shut hK).isClosed) := by
  have hne : ∃ y ∈ closure (points W), y ≠ 0 := by
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 W.isOpen 0 h0
    refine ⟨((ε / 2 : ℝ) : ℂ), subset_closure (hB ?_), Complex.ofReal_ne_zero.2 (by positivity)⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have h1 : ZBAdmissible (⟨(closure (points W))ᶜ, isClosed_closure.isOpen_compl⟩ : Opens ℂ) :=
    adm_of_anch (N22_1Fin.anch_compl isClosed_closure hc.closure (subset_closure h0) hne)
  let V' : Opens ℂ := ⟨(· + -z) ⁻¹' (closure (points W))ᶜ,
    (isClosed_closure.isOpen_compl).preimage (continuous_id.add continuous_const)⟩
  have h2 : ZBAdmissible V' := N30_2Around.zbAdmissible_translate (-z) h1 rfl
  refine InteractingSLE.GFF.zbAdmissible_mono (fun w hw => ?_) h2
  show w + -z ∈ (closure (points W))ᶜ
  exact fun hw' => hw.2 ⟨_, hw', neg_add_cancel_right w z⟩

end IGBlueprint.Lib.N25_1Fin
