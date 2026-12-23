import IGBlueprint.Lib.N77_5FinPrdFgoPin

/-!
# 77.5, geometry given the first path: the filled stubs and the disk of the second ribbon

`fil c o`: the points which the curve `c` separates from `o`. A connected set off the curve with a boundary point off the filling is off the
filling. `inner_ends`, `outer_ends`: the exterior part starts at a contact of the inner stub with its translate and ends at one of the outer stub.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N77_5FinPrd.Fgo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N77_5FinFst.Len

local notation "𝕀" => unitInterval

/-- The filling of a curve seen from the point `o`. -/
def fil (c : Curve) (o : Sph) : Set Sph := (connectedComponentIn c.traceᶜ o)ᶜ

variable {c : Curve} {o p : Sph} {O K : Set Sph}

theorem comp_open (c : Curve) (p : Sph) : IsOpen (connectedComponentIn c.traceᶜ p) :=
  (Sgo.trace_comp c).isClosed.isOpen_compl.connectedComponentIn

/-- A connected set off the curve does not meet the filling and its complement. -/
theorem fil_sep (hK : IsPreconnected K) (hd : Disjoint K c.trace) (h1 : (K ∩ fil c o).Nonempty) (h2 : (K ∩ (fil c o)ᶜ).Nonempty) : False := by
  obtain ⟨q, hq, hq'⟩ := h2
  obtain ⟨r, hr, hr'⟩ := h1
  rw [fil, compl_compl] at hq'
  refine hr' ?_
  rw [connectedComponentIn_eq hq']
  exact hK.subset_connectedComponentIn hq (fun y hy => Set.disjoint_left.1 hd hy) hr

theorem fil_off (hO : IsPreconnected O) (hd : Disjoint O c.trace) (hp : p ∈ closure O) (hp' : p ∉ fil c o) : Disjoint O (fil c o) := by
  rw [Set.disjoint_left]
  intro q hq hq'
  rw [fil, notMem_compl_iff] at hp'
  obtain ⟨r, hr, hr'⟩ := mem_closure_iff.1 hp _ (comp_open c o) hp'
  exact fil_sep hO hd ⟨q, hq, hq'⟩ ⟨r, hr', by rw [fil, compl_compl]; exact hr⟩

/-- A boundary point in the filling of a connected set off the filling is on the curve. -/
theorem fil_bdry (_hO : IsPreconnected O) (hd : Disjoint O (fil c o)) (hp : p ∈ closure O) (hp' : p ∈ fil c o) : p ∈ c.trace := by
  by_contra hn
  obtain ⟨r, hr, hr'⟩ := mem_closure_iff.1 hp _ (comp_open c p) (mem_connectedComponentIn hn)
  have h1 : r ∈ connectedComponentIn c.traceᶜ o := by
    have := Set.disjoint_left.1 hd hr'
    rwa [fil, notMem_compl_iff] at this
  refine hp' ?_
  rw [connectedComponentIn_eq h1, ← connectedComponentIn_eq hr]
  exact mem_connectedComponentIn hn

variable {A D E M F : Curve} {x : DirectedPair} {a b : Passage} {T U σ₁ σ₂ : ℝ} {t : ℝ → ℝ}

/-- Times over a common point of the two neighbouring lifts. -/
theorem arcs_of {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (h : b.pos (N29_5Fin.lt σ) ∈ range a.pos ∧ b.pos (N29_5Fin.lt σ) ∈ range (a.translate 1).pos) {i : ℤ} (hi : i = 0 ∨ i = 1) :
    ∃ u ∈ Ioo (0 : ℝ) 1, lineArc b.pos σ = lineArc (a.translate i).pos u := by
  have h' : b.pos (N29_5Fin.lt σ) ∈ range (a.translate i).pos := by
    rcases hi with rfl | rfl
    · rw [N77_5Tips.translate_zero]; exact h.1
    · exact h.2
  obtain ⟨s, hs⟩ := h'
  obtain ⟨u, hu, rfl⟩ := N29_5Fin.exists_lt s
  exact ⟨u, hu, by rw [N29_5Fin.lineArc_mid hσ, N29_5Fin.lineArc_mid hu, hs]⟩

theorem ex_arc {σ u : ℝ} {i : ℤ} (h : lineArc b.pos σ = lineArc (a.translate i).pos u) : ex b σ = ex a u := by
  rw [← ex_shift a i]; exact congrArg (fun z => expPacked (pt z)) h

/-- **The exterior part starts at a contact of the inner stub with its translate.** -/
theorem inner_ends (ho : orderedLifts a b x) (S : Stb A D a T U) (H : Tms E M F b σ₁ σ₂ t) (hOp : IsPreconnected O) (hsub : M.openTrace ⊆ O)
    (hA : A.trace ⊆ x.1.trace) (hAD : Disjoint A.trace D.trace) (hmid : ∀ u ∈ Ioo T U, ex a u ∉ A.trace)
    (hE : E.trace ⊆ fil A o) (hO : Disjoint O (fil A o)) (hst : M.start ∈ closure O) (hin : M.start ∈ fil A o) :
    ∀ i : ℤ, i = 0 ∨ i = 1 → ∃ u ∈ Icc 0 T, lineArc b.pos σ₁ = lineArc (a.translate i).pos u := by
  intro i hi
  rcases H.h1.1.eq_or_lt with h0 | h0
  · exact ⟨0, ⟨le_rfl, S.mT.1.le⟩, by rw [← h0, N29_5Fin.lineArc_zero, N29_5Fin.lineArc_zero]⟩
  have hσ : σ₁ ∈ Ioo (0 : ℝ) 1 := ⟨h0, H.h12.trans_le H.h2.2⟩
  have hz : ex b σ₁ ∈ A.trace := by rw [H.e₁]; exact fil_bdry hOp hO hst hin
  have h := pinch ho hσ (hA hz) (P := E.trace) (Q := O) h0 H.h12 (fun τ hτ _ => H.pre τ ⟨hτ.1.le, hτ.2.le⟩)
    (fun τ hτ _ => by obtain ⟨h1, h2⟩ := H.tm τ hτ; rw [h2]; exact hsub ⟨_, h1, rfl⟩) fun K hK hd h1 h2 =>
      fil_sep hK (hd.mono_right hA) (h1.mono (inter_subset_inter_right _ hE))
        (h2.mono (inter_subset_inter_right _ fun y hy => Set.disjoint_left.1 hO hy))
  obtain ⟨u, hu, e⟩ := arcs_of hσ h hi
  rw [ex_arc e] at hz
  refine ⟨u, ⟨hu.1.le, not_lt.1 fun hn => ?_⟩, e⟩
  rcases lt_or_ge u U with h1 | h1
  · exact hmid u ⟨hn, h1⟩ hz
  · exact Set.disjoint_left.1 hAD hz (by rw [← S.trD]; exact ⟨u, ⟨h1, hu.2.le⟩, rfl⟩)

/-- **The exterior part ends at a contact of the outer stub with its translate.** -/
theorem outer_ends (ho : orderedLifts a b x) (S : Stb A D a T U) (H : Tms E M F b σ₁ σ₂ t) (hOp : IsPreconnected O) (hsub : M.openTrace ⊆ O)
    (hD : D.trace ⊆ x.1.trace) (hAD : Disjoint A.trace D.trace) (hmid : ∀ u ∈ Ioo T U, ex a u ∉ D.trace)
    (hF : F.trace ⊆ fil D o) (hO : Disjoint O (fil D o)) (hst : M.finish ∈ closure O) (hin : M.finish ∈ fil D o) :
    ∀ i : ℤ, i = 0 ∨ i = 1 → ∃ u ∈ Icc U 1, lineArc b.pos σ₂ = lineArc (a.translate i).pos u := by
  intro i hi
  rcases H.h2.2.eq_or_lt with h0 | h0
  · exact ⟨1, ⟨S.mU.2.le, le_rfl⟩, by rw [h0, N29_5Fin.lineArc_one, N29_5Fin.lineArc_one]⟩
  have hσ : σ₂ ∈ Ioo (0 : ℝ) 1 := ⟨H.h1.1.trans_lt H.h12, h0⟩
  have hz : ex b σ₂ ∈ D.trace := by rw [H.e₂]; exact fil_bdry hOp hO hst hin
  have h := pinch ho hσ (hD hz) (P := O) (Q := F.trace) H.h12 h0
    (fun τ hτ _ => by obtain ⟨h1, h2⟩ := H.tm τ hτ; rw [h2]; exact hsub ⟨_, h1, rfl⟩) (fun τ hτ _ => H.post τ ⟨hτ.1.le, hτ.2.le⟩)
      fun K hK hd h1 h2 => fil_sep hK (hd.mono_right hD) (h2.mono (inter_subset_inter_right _ hF))
        (h1.mono (inter_subset_inter_right _ fun y hy => Set.disjoint_left.1 hO hy))
  obtain ⟨u, hu, e⟩ := arcs_of hσ h hi
  rw [ex_arc e] at hz
  refine ⟨u, ⟨not_lt.1 fun hn => ?_, hu.2.le⟩, e⟩
  rcases le_or_gt u T with h1 | h1
  · exact Set.disjoint_left.1 hAD (by rw [← S.trA]; exact ⟨u, ⟨hu.1.le, h1⟩, rfl⟩) hz
  · exact hmid u ⟨h1, hn⟩ hz

end IGBlueprint.Lib.N77_5FinPrd.Fgo
