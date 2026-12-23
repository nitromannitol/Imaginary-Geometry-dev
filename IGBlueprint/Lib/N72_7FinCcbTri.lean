import IGBlueprint.Lib.N47_2FinWalDet
import IGBlueprint.Lib.N42_4FinChd
import IGBlueprint.Lib.N62_7FinGeo
import IGBlueprint.Lib.N59_1FinTrkLin
import InteractingSLE.Spec.AuditFix.FrontierTopology

/-!
# Node 72.7, `CcpBank`: the topological facts of the two walks and the chord

`tri_top`: the left walk is the chord of a proper curve `γ` from `0`. The trace of the chord is in the closed half-plane, contains `γ`, does not meet the left side of `γ`, each of its
points is a limit of its points in the open half-plane, and `γ` has no arc on the positive line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N72_7Fin.Ccb

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_1
open IGBlueprint.Lib.N47_2Fin.Wal (Tri exists_proper)
open InteractingSLE (leftSideOf rightSideOf)
open InteractingSLE.Supp9B (IsProperCurve isClosed_image)

theorem range_closed {γ : ℝ≥0 → ℂ} (h : IsProperCurve γ) : IsClosed (range γ) := by
  rw [← image_univ]; exact isClosed_image h isClosed_univ

/-- The limits, in the plane. -/
theorem lim_of {J : Set Sph} (h : J ⊆ closure (J ∩ pt '' QuantumZipper.H)) {z : ℂ} (hz : pt z ∈ J) : z ∈ closure ({w : ℂ | pt w ∈ J} ∩ QuantumZipper.H) := by
  refine mem_closure_iff.2 fun U hU hzU => ?_
  obtain ⟨_, ⟨w, hw, rfl⟩, h1, w', hw', e⟩ := mem_closure_iff.1 (h hz) _ (OnePoint.isOpenEmbedding_coe.isOpenMap U hU) ⟨z, hzU, rfl⟩
  have e' : w' = w := OnePoint.coe_injective e
  exact ⟨w, hw, h1, e' ▸ hw'⟩

theorem tri_top {L R Y : Curve} (h : Tri L R Y) : ∃ (γ : ℝ≥0 → ℂ) (hγ : IsProperCurve γ), γ 0 = 0 ∧ chordOf hγ = L ∧ L.finiteTrace = range γ ∧
    range γ ⊆ (Y.map exchange).finiteTrace ∧ (∀ z ∈ (Y.map exchange).finiteTrace, 0 ≤ z.im) ∧ (Y.map exchange).finiteTrace ∩ leftSideOf (range γ) = ∅ ∧
    (∀ z ∈ (Y.map exchange).finiteTrace, z ∈ closure ((Y.map exchange).finiteTrace ∩ QuantumZipper.H)) ∧
    ∀ S ⊆ range γ ∩ ((↑) : ℝ → ℂ) '' Ioi 0, IsPreconnected S → S.Subsingleton := by
  obtain ⟨γ, hγ, hγ0, hL⟩ := exists_proper h.sL h.hL
  obtain ⟨γ', hγ', hγ0', hR⟩ := exists_proper h.sR h.hR
  have eL : L.finiteTrace = range γ := by rw [← hL]; exact chordOf_finiteTrace hγ
  have eR : R.finiteTrace = range γ' := by rw [← hR]; exact chordOf_finiteTrace hγ'
  obtain ⟨a, ha, rfl⟩ := h.nice
  obtain ⟨k1, k2⟩ := N42_4Fin.nice_ok ha
  set K := (a.path.map exchange).finiteTrace with hK
  have hKL : range γ ⊆ K := fun z hz => by
    rw [← eL] at hz; exact h.backL.1 hz
  have hlim : ∀ z ∈ K, z ∈ closure (K ∩ QuantumZipper.H) := fun z hz => lim_of k2 hz
  refine ⟨γ, hγ, hγ0, hL, eL, hKL, fun z hz => ?_, by rw [← eL]; exact h.offL, hlim, fun S hS hSc => ?_⟩
  · have h1 := hlim z hz
    exact closure_minimal (fun w hw => le_of_lt (show (0 : ℝ) < w.im from hw.2)) (isClosed_le continuous_const Complex.continuous_im) h1
  · by_contra h1
    have h2 : ∀ x : ℝ, x ∈ Ioi (0 : ℝ) → (x : ℂ) ∈ K → (x : ℂ) ∈ range γ' := fun x hx hxK =>
      InteractingSLE.AuditFix.Frontier.ofReal_mem_of_frontier (K := K) (I := Ioi 0) (range_closed hγ') (by rw [← eR]; exact h.offR) (fun x _ hx => hlim _ hx) hx hxK
    obtain ⟨a, ha, b, hb, hab⟩ := not_subsingleton_iff.1 h1
    obtain ⟨-, a', ha', rfl⟩ := hS ha
    obtain ⟨-, b', hb', rfl⟩ := hS hb
    have hre : IsPreconnected (Complex.re '' S) := hSc.image _ Complex.continuous_re.continuousOn
    have h3 : uIcc a' b' ⊆ Complex.re '' S := hre.ordConnected.uIcc_subset ⟨_, ha, Complex.ofReal_re _⟩ ⟨_, hb, Complex.ofReal_re _⟩
    have hne : a' ≠ b' := fun e => hab (by rw [e])
    refine h.noArc (linePiece a' b') (N59_1Fin.line_simple hne).1 ?_
    rw [N62_7Fin.Slit.line_trace]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, hwx⟩ := h3 hx
    obtain ⟨hw1, y, hy, rfl⟩ := hS hw
    rw [Complex.ofReal_re] at hwx
    subst hwx
    have h4 : (y : ℂ) ∈ L.finiteTrace := by rw [eL]; exact hw1
    have h5 : (y : ℂ) ∈ R.finiteTrace := by rw [eR]; exact h2 y hy (hKL hw1)
    exact ⟨h4, h5⟩

end IGBlueprint.Lib.N72_7Fin.Ccb
