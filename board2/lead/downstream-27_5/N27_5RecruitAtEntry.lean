import IGBlueprint.Lib.N27_5RecruitedCut
import IGBlueprint.Lib.N27_5EntryClearance

/-! Apply the already fixed dense-helper property at the two actual
last entries. The clocks chosen here are deterministic selections on
the countable conull carrier of ShortHelpers. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N27_5RecruitAtEntry
open N27_5RecruitedCut N27_5FreshCover N27_5EntryClearance

/-- A fresh interval can be restricted while retaining the original
whole-history freshness predicate. -/
theorem fresh_mono {a : Passage} {r v R V : ℝ} (h : a.freshInterval r v)
    (hr : r≤R) (hv : V≤v) (hRV : R<V) : a.freshInterval R V :=
  ⟨hRV,(Icc_subset_Icc hr hv).trans h.2.1,fun x hx=>h.2.2 x (Icc_subset_Icc hr hv hx)⟩

/-- For a single ordinary representative, choose the merger before
the actual entry and put the rational cut strictly before the
specified working visit. The label lies in its fixed dense sublist. -/
theorem exists_recruited_entry {a : Passage} {b : ℕ→Passage} {J : Set ℕ}
    {k r e s v : ℝ} {D N : Set ℂ}
    (hre : r<e) (hes : e<s) (hsv : s<v) (ha : a.freshInterval r v)
    (hN : IsOpen N) (heN : a.pos e∈N) (heD : a.pos e∉D)
    (hAfter : a.pos '' Ioc e v⊆D)
    (hShort : ∀ R E V, R<E→E<V→a.freshInterval R V→
      ∀ O∈𝓝 (a.pos R),∃ i∈J,a.confinedHelper (b i) k R E V O) :
    ∃ (i : ℕ) (u : ℝ), i∈J ∧ e<u ∧ u<s ∧ Nonempty (Cut a (b i) k e u v D N) := by
  have hC := (freshInterval_geometry ha).1
  have hAt : ContinuousAt a.pos e := hC.continuousAt (Icc_mem_nhds hre (hes.trans hsv))
  obtain ⟨δ,hδ,hδN⟩ := Metric.mem_nhds_iff.1 (hAt (hN.mem_nhds heN))
  let ε := min δ (min (e-r) (s-e))/2
  have hε : 0<ε := half_pos (lt_min hδ (lt_min (sub_pos.2 hre) (sub_pos.2 hes)))
  have hεδ : ε<δ := (half_lt_self (lt_min hδ (lt_min (sub_pos.2 hre) (sub_pos.2 hes)))).trans_le (min_le_left _ _)
  have hεr : ε<e-r := (half_lt_self (lt_min hδ (lt_min (sub_pos.2 hre) (sub_pos.2 hes)))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hεs : ε<s-e := (half_lt_self (lt_min hδ (lt_min (sub_pos.2 hre) (sub_pos.2 hes)))).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  let R := e-ε
  let u := e+ε
  have hR : r≤R := by dsimp [R];linarith
  have hRe : R<e := by dsimp [R];linarith
  have heu : e<u := by dsimp [u];linarith
  have hus : u<s := by dsimp [u];linarith
  have hNear : a.pos '' Icc R u⊆N := by
    rintro _ ⟨x,hx,rfl⟩
    apply hδN
    rw [mem_ball,Real.dist_eq,abs_lt]
    change e-ε≤x ∧ x≤e+ε at hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hRN : a.pos R∈N := hNear (mem_image_of_mem _ ⟨le_rfl,hRe.le.trans heu.le⟩)
  have hFresh := fresh_mono ha hR le_rfl (hRe.trans (hes.trans hsv))
  obtain ⟨i,hi,hConf⟩ := hShort R e v hRe (hes.trans hsv) hFresh N (hN.mem_nhds hRN)
  exact ⟨i,u,hi,heu,hus,exists_cut heu (hus.trans hsv) hFresh hConf hNear heD hAfter⟩

/-- Two distinct boundary entries yield new, distinct ordinary helpers
from disjoint assigned sublists. Their closed pasts and the two open
continuations have precisely the required opposing clearances. -/
theorem exists_pair_cuts {a b : Passage} {A : ℕ→Passage} {J L : Set ℕ}
    {k r R e f s t v V : ℝ} {D O : Set ℂ}
    (hre : r<e) (hes : e<s) (hsv : s<v) (hRf : R<f) (hft : f<t) (htV : t<V)
    (ha : a.freshInterval r v) (hb : b.freshInterval R V)
    (hD : IsOpen D) (hO : IsOpen O)
    (he : a.pos e∈frontier D) (hf : b.pos f∈frontier D) (hNe : a.pos e≠b.pos f)
    (heO : a.pos e∈O) (hfO : b.pos f∈O)
    (haAfter : ∀ x∈Ioc e v,a.pos x∈D) (hbAfter : ∀ x∈Ioc f V,b.pos x∈D)
    (hJL : Disjoint J L)
    (hShortA : ∀ R E V, R<E→E<V→a.freshInterval R V→
      ∀ N∈𝓝 (a.pos R),∃ i∈J,a.confinedHelper (A i) k R E V N)
    (hShortB : ∀ R E V, R<E→E<V→b.freshInterval R V→
      ∀ N∈𝓝 (b.pos R),∃ i∈L,b.confinedHelper (A i) k R E V N) :
    ∃ (i j : ℕ) (u U : ℝ) (N M : Set ℂ), i∈J ∧ j∈L ∧ i≠j ∧
      e<u ∧ u<s ∧ f<U ∧ U<t ∧ Disjoint N M ∧
      Disjoint N (b.pos '' Ioc f V) ∧ Disjoint M (a.pos '' Ioc e v) ∧
      Nonempty (Cut a (A i) k e u v D N) ∧ Nonempty (Cut b (A j) k f U V D M) := by
  obtain ⟨ε,hε,δ,hδ,hεO,hδO,hSep⟩ := exists_postentry_neighborhoods hD hO
    ((freshInterval_geometry ha).1.mono (Icc_subset_Icc_left hre.le))
    ((freshInterval_geometry hb).1.mono (Icc_subset_Icc_left hRf.le))
    he hf hNe heO hfO haAfter hbAfter
  let N := ball (a.pos e) ε
  let M := ball (b.pos f) δ
  have heD : a.pos e∉D := by have h:=he.2; rwa [hD.interior_eq] at h
  have hfD : b.pos f∉D := by have h:=hf.2; rwa [hD.interior_eq] at h
  have hNM : Disjoint N M := hSep.mono ball_subset_closedBall ball_subset_closedBall
  have hNB : Disjoint N (b.pos '' Ioc f V) := Set.disjoint_left.2 fun z hz hB=>
    (hεO (ball_subset_closedBall hz)).2 (image_mono Ioc_subset_Icc_self hB)
  have hMA : Disjoint M (a.pos '' Ioc e v) := Set.disjoint_left.2 fun z hz hA=>
    (hδO (ball_subset_closedBall hz)).2 (image_mono Ioc_subset_Icc_self hA)
  obtain ⟨i,u,hi,heu,hus,hCut⟩ := exists_recruited_entry hre hes hsv ha isOpen_ball
    (mem_ball_self hε) heD (fun _ ⟨x,hx,rfl⟩=>haAfter x hx) hShortA
  obtain ⟨j,U,hj,hfU,hUt,hCut'⟩ := exists_recruited_entry hRf hft htV hb isOpen_ball
    (mem_ball_self hδ) hfD (fun _ ⟨x,hx,rfl⟩=>hbAfter x hx) hShortB
  have hij : i≠j := fun heq=>Set.disjoint_left.1 hJL hi (heq.symm ▸ hj)
  exact ⟨i,j,u,U,N,M,hi,hj,hij,heu,hus,hfU,hUt,hNM,hNB,hMA,hCut,hCut'⟩

end IGBlueprint.Lib.N27_5RecruitAtEntry

#print axioms IGBlueprint.Lib.N27_5RecruitAtEntry.fresh_mono
#print axioms IGBlueprint.Lib.N27_5RecruitAtEntry.exists_recruited_entry
#print axioms IGBlueprint.Lib.N27_5RecruitAtEntry.exists_pair_cuts
