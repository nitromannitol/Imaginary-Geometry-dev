import IGBlueprint.CompactExits
import Mathlib.Topology.Connected.LocallyPathConnected
import LQGMetric.Field.StandardBorelDistOn

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint LQGMetric

def componentWindow (U : Window) (n : ℕ) : Window :=
  ⟨connectedComponentIn (interior (exhaustK U n : Set ℂ)) 0,isOpen_interior.connectedComponentIn⟩

theorem componentWindow_mono (U : Window) : Monotone (fun n=>points (componentWindow U n)) :=
  fun _ _ h=>connectedComponentIn_mono _ (interior_mono (exhaustK_mono U h))

theorem componentWindow_compact (U : Window) (n : ℕ) :
    insideCompactly (componentWindow U n) U := by
  have hsub : points (componentWindow U n)⊆exhaustK U n :=
    (connectedComponentIn_subset _ _).trans interior_subset
  have hcl := closure_minimal hsub (exhaustK U n).isCompact.isClosed
  exact ⟨(exhaustK U n).isCompact.of_isClosed_subset isClosed_closure hcl,hcl.trans (exhaustK_subset U n)⟩

theorem componentWindow_union (U : Window) (hU : IsConnected (points U)) (h0 : 0∈points U) :
    ⋃ n,points (componentWindow U n)=points U := by
  apply le_antisymm
  · exact iUnion_subset fun n=>subset_closure.trans (componentWindow_compact U n).2
  · intro z hz
    have hpath := (U.isOpen.isConnected_iff_isPathConnected.1 hU).joinedIn 0 h0 z hz
    let γ := hpath.somePath
    have hγ : IsCompact (range γ) := isCompact_range γ.continuous
    have hγU : range γ⊆points U := range_subset_iff.2 hpath.somePath_mem
    obtain ⟨K,hK,hsub,hKU⟩ := exists_compact_between hγ U.isOpen hγU
    obtain ⟨n,hn⟩ := exists_exhaustK_superset U hK hKU
    have hc : range γ⊆interior (exhaustK U n : Set ℂ) := hsub.trans (interior_mono hn)
    have hγ0 : (0:ℂ)∈range γ := ⟨0,γ.source⟩
    have hγz : z∈range γ := ⟨1,γ.target⟩
    exact mem_iUnion.2 ⟨n,(isPreconnected_range γ.continuous).subset_connectedComponentIn hγ0 hc hγz⟩

theorem compact_in_componentWindow (U : Window) (hU : IsConnected (points U)) (h0 : 0∈points U)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K⊆points U) :
    ∃ n,K⊆points (componentWindow U n) := by
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover (fun n=>points (componentWindow U n))
    (fun n=>(componentWindow U n).isOpen) (by rwa [componentWindow_union U hU h0])
  refine ⟨S.sup id,?_⟩
  intro z hz
  obtain ⟨n,hn⟩ := mem_iUnion.1 (hS hz)
  obtain ⟨hmem,hz'⟩ := mem_iUnion.1 hn
  exact componentWindow_mono U (Finset.le_sup (f:=id) hmem) hz'

theorem exists_exhausts {U : Window} (hU : IsConnected (points U)) (h0 : 0∈points U) :
    ∃ V : ℕ→Window,(∀ i,exitWindow (V i) U ∧ insideCompactly (V i) (V (i+1))) ∧
      ⋃ i,points (V i)=points U := by
  obtain ⟨n0,hn0⟩ := compact_in_componentWindow U hU h0 isCompact_singleton
    (singleton_subset_iff.2 h0)
  have hn (n : ℕ) : ∃ k,n<k ∧ closure (points (componentWindow U n))⊆points (componentWindow U k) := by
    obtain ⟨k,hk⟩ := compact_in_componentWindow U hU h0
      (componentWindow_compact U n).1 (componentWindow_compact U n).2
    exact ⟨max (n+1) k,lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
      hk.trans (componentWindow_mono U (le_max_right _ _))⟩
  choose k hk hkc using hn
  let N : ℕ→ℕ := Nat.rec n0 (fun _ n=>k n)
  have hN (n : ℕ) : N (n+1)=k (N n) := rfl
  have hNmono : Monotone N := monotone_nat_of_le_succ fun n=>by rw [hN];exact (hk _).le
  have hNge (n : ℕ) : n≤N n := by
    induction n with
    | zero=>exact Nat.zero_le _
    | succ n ih=>exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (show N n < N (n+1) by rw [hN];exact hk _))
  let V (n : ℕ) := componentWindow U (N n)
  have hV0 (n : ℕ) : 0∈points (V n) :=
    componentWindow_mono U (hNmono (Nat.zero_le n)) (hn0 (mem_singleton _))
  refine ⟨V,⟨fun n=>⟨⟨hV0 n,?_ ,componentWindow_compact U (N n)⟩,
    ⟨(componentWindow_compact U (N n)).1,?_⟩⟩,?_⟩⟩
  · apply isConnected_connectedComponentIn_iff.2
    exact connectedComponentIn_subset _ _ (hV0 n)
  · change closure (points (componentWindow U (N n)))⊆points (componentWindow U (N (n+1)))
    rw [hN]
    exact hkc (N n)
  · apply le_antisymm
    · exact iUnion_subset fun n=>subset_closure.trans (componentWindow_compact U (N n)).2
    · intro z hz
      rw [← componentWindow_union U hU h0] at hz
      obtain ⟨n,hn⟩ := mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨n,componentWindow_mono U (hNge n) hn⟩

end IGBlueprint.Lib.N22_1
