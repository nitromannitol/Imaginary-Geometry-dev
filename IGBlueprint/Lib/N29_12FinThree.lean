import IGBlueprint.Lib.N29_12FinTwo
import IGBlueprint.Lib.N25_6FinLate

/-!
# Node 29.12: the conic ray and the flow path

`near_iso`: up to a live time a conic ray is a plane conic ray of a good plane field, which agrees
with the given field on a given compact set. `conic_self`, `conic_count`: the third conclusion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N25_1Fin (Rg mem_around)

variable {p : Seed} {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray}
  {F : WPField (sd p.q).r → PlaneRay} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {φ θ : ℝ}
  {w : ℂ} {U : Window} {h : Fld U} {γ : Ray}

/-- **A conic ray is a plane conic ray up to a live time.** -/
theorem near_iso (hN : Near p Φ θ (Pln hk hG F φ w Φ S θ) h γ) (hrg : Rg p (around U 0) γ)
    (hfi : Fine (around U 0) γ) {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K)
    (hKU : K ⊆ points U) (h0 : (0 : ℂ) ∈ K) {t : ℝ} (ht : t ∈ N25_6Fin.Alive (around U 0) γ) :
    ∃ c H, K ⊆ points (cw c) ∧ insideCompactly (cw c) U ∧ Pln hk hG F φ w Φ S θ H ∧
      fieldCongr p.r (restrictField (cw c) h) (restrictField (cw c) H) ∧
      ∃ T T' : ℝ, t < T ∧ ∃ e : Iic T ≃o Iic T', ∀ r : Iic T,
        pos (con Φ θ H) 0 (e r) = (Passage.fromRay U 0 γ p θ).pos r := by
  have hU0 : ∀ v ∈ points (around U 0), v ∈ points U := fun v hv => by
    have := mem_around.1 hv; rwa [add_zero] at this
  have h0U : ∀ v ∈ points U, v ∈ points (around U 0) := fun v hv =>
    mem_around.2 (by rwa [add_zero])
  obtain ⟨n, htn, -, hpos⟩ := hfi.at_live ht
  set K' : Set ℂ := (γ n).trace t with hK'
  have hK'U : K' ⊆ points U := by
    rintro _ (rfl | ⟨q, hq, rfl⟩)
    · exact hKU h0
    · have hqA : q ∈ N25_6Fin.Alive (around U 0) γ := low_alive ht hq
      rw [← hpos q hq]
      exact hU0 _ (hfi.walks.pos_mem hqA)
  have hK'0 : (0 : ℂ) ∈ K' := mem_insert _ _
  have hK'c : IsConnected K' := connected_trace (hrg.adm n).tendsto (hrg.adm n).continuous_η t
  obtain ⟨c, hc1, hc2, hc3⟩ := window_of U.isOpen (hK.union ((hrg.adm n).compact_trace t))
    ⟨⟨0, Or.inl h0⟩, hKc.isPreconnected.union 0 h0 hK'0 hK'c.isPreconnected⟩
    (union_subset hKU hK'U)
  have hloc : ∀ s ∈ N25_6Fin.Alive (around U 0) γ, LocArc (N25_6Fin.posAt (around U 0) γ) s :=
    fun s hs => by
      have h1 := locArc_of ((hfi.isPath (p := p) (θ := θ) (j := 0)).arc s hs)
      refine LocArc.shiftBy h1 0 ?_
      filter_upwards [(isOpen_alive hfi.walks).mem_nhds hs] with r hr
      rw [hfi.pos_eq hr, add_zero, add_zero]
  obtain ⟨a, b, hP, hb, T, htT, hTA, hst, hη⟩ := stop_in hrg hfi ht hloc (cw c).isOpen
    (fun v hv => h0U v (hc3.2 (subset_closure hv))) (hc1 (Or.inl h0))
    fun q hq => hc1 (Or.inr (by rw [hpos q hq]; exact mem_insert_of_mem _ ⟨q, hq, rfl⟩))
  have hP' : Pr (cw a) (cw c) := ⟨hP.1, hP.2.1, hc2,
    ⟨compact_cw a, hP.2.2.2.1.2.trans (subset_closure.trans hb)⟩, compact_cw c⟩
  obtain ⟨H, hH, hf, hpath⟩ := hN a c hP' hc3
  have hs' := stp_of_nice hH.nice (cw a)
  obtain ⟨e, he⟩ := iso_of_prefix hst.geo hs'.geo hst.arc hs'.arc
    (hst.pre.trans (hpath.trans hs'.pre.symm))
  refine ⟨c, H, fun v hv => hc1 (Or.inl hv), hc3, hH, hf, T, _, htT, e, fun r => ?_⟩
  rw [hfi.pos_eq (low_alive hTA r.2), ← hη r r.2]
  show (con Φ θ H).η (e r) + 0 = _
  rw [he r]

/-- The conic ray does not cross itself. -/
theorem conic_self (hN : Near p Φ θ (Pln hk hG F φ w Φ S θ) h γ) (hrg : Rg p (around U 0) γ)
    (hfi : Fine (around U 0) γ) (h0 : (0 : ℂ) ∈ points U) :
    (Passage.fromRay U 0 γ p θ).selfCrossings = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro ⟨s, t⟩ ⟨hcr, hst⟩
  have hst : s < t := hst
  have ht : t ∈ N25_6Fin.Alive (around U 0) γ := by
    obtain ⟨-, ⟨-, ⟨d, hd, hI, -⟩, -⟩, -⟩ := hcr
    exact hI ⟨by linarith, by linarith⟩
  obtain ⟨c, H, -, -, hH, -, T, T', htT, e, he⟩ := near_iso hN hrg hfi isCompact_singleton
    isConnected_singleton (singleton_subset_iff.2 h0) rfl ht
  have g1 := germ_of_iso e he ⟨s, (hst.trans htT).le⟩ (hst.trans htT)
  have g2 := germ_of_iso e he ⟨t, htT.le⟩ htT
  have h4 := (XP.of_cross hcr).germ g1 g2
  rw [← hH.path] at h4
  exact grid_self hH.grid (mem_hts₀ _ _) _ _ h4

/-- **The crossings of the conic ray and the flow path.** -/
theorem conic_count (hp : p.good) (hN : Near p Φ θ (Pln hk hG F φ w Φ S θ) h γ)
    (hrg : Rg p (around U 0) γ) (hfi : Fine (around U 0) γ) (h0 : (0 : ℂ) ∈ points U)
    (hUc : IsConnected (points U)) {a : OffRay} (hc : Continuous a.u) (hU : range a.pos ⊆ points U)
    (hu : ∀ t > 0, Fl hk hG F φ w p h a.u t) :
    ((Passage.fromRay U 0 γ p θ).crossPairs a.passage).encard ≤ (⌈period p.q / p.r⌉₊ : ℕ∞) := by
  set A := Passage.fromRay U 0 γ p θ with hA
  set N := ⌈period p.q / p.r⌉₊ with hNd
  by_contra hcon
  have hle : ((N + 1 : ℕ) : ℕ∞) ≤ (A.crossPairs a.passage).encard := by
    push_cast; exact Order.add_one_le_of_lt (not_le.1 hcon)
  obtain ⟨s, hs, hcard⟩ := exists_subset_encard_eq hle
  have hfin : s.Finite := finite_of_encard_eq_coe hcard
  have hne : s.Nonempty := by
    rw [← encard_pos, hcard]; exact_mod_cast Nat.succ_pos N
  -- all the times are before two finite times
  have hA1 : ∀ q ∈ s, q.1 ∈ N25_6Fin.Alive (around U 0) γ := fun q hq => by
    obtain ⟨-, ⟨⟨d, hd, hI, -⟩, -, -⟩, -⟩ := hs hq
    exact hI ⟨by linarith, by linarith⟩
  have hA2 : ∀ q ∈ s, 0 < q.2 := fun q hq => by
    obtain ⟨-, ⟨-, ⟨d, hd, hI, -⟩, -⟩, -⟩ := hs hq
    exact hI ⟨by linarith, by linarith⟩
  obtain ⟨q₁, hq₁, hmax⟩ := exists_max_image s Prod.fst hfin hne
  obtain ⟨q₂, hq₂, hmax'⟩ := exists_max_image s Prod.snd hfin hne
  set X := q₂.2 + 1 with hX
  have hX0 : 0 < X := by have := hA2 q₂ hq₂; linarith
  have hpc : Continuous a.pos := Complex.continuous_exp.comp hc
  -- a connected compact set with the flow path and the origin
  have hpconn : IsPathConnected (points U) := (U.isOpen.isConnected_iff_isPathConnected).1 hUc
  obtain ⟨ζ, hζ⟩ := hpconn.joinedIn 0 h0 (a.pos 0) (hU ⟨0, rfl⟩)
  set K : Set ℂ := range ζ ∪ a.pos '' Icc 0 X with hK
  have hKcpt : IsCompact K := (isCompact_range ζ.continuous).union (isCompact_Icc.image hpc)
  have hKc : IsConnected K := by
    refine ⟨⟨0, Or.inl ⟨0, ζ.source⟩⟩, IsPreconnected.union (a.pos 0) ⟨1, ζ.target⟩
      ⟨0, ⟨le_rfl, hX0.le⟩, rfl⟩ (isPreconnected_range ζ.continuous)
      ((isPreconnected_Icc).image _ hpc.continuousOn)⟩
  have hKU : K ⊆ points U := union_subset (by rintro _ ⟨r, rfl⟩; exact hζ r)
    ((image_subset_range _ _).trans hU)
  obtain ⟨c, H, h1, h2, hH, hf, T, T', htT, e, he⟩ := near_iso hN hrg hfi hKcpt hKc hKU
    (Or.inl ⟨0, ζ.source⟩) (hA1 q₁ hq₁)
  obtain ⟨j, hj⟩ := Fl.plane hX0 (subset_closure.trans h2.2) hf hu
    fun q hq => h1 (Or.inr ⟨q, hq, rfl⟩)
  have hcount := pln_count hp hH (hc.comp (stretch_cont X)) hj
  -- the crossings go to the plane
  have hlt : ∀ q ∈ s, q.1 < T := fun q hq => (hmax q hq).trans_lt htT
  have key : ∀ q : ℝ × ℝ, ∃ q' : ℝ × ℝ, q ∈ s → ((∃ hq : q.1 ≤ T, ((e ⟨q.1, hq⟩ : Iic T') : ℝ) = q'.1) ∧
      stretch X q'.2 = q.2) := fun q => by
    by_cases hq : q ∈ s
    · obtain ⟨x, hx⟩ := exists_stretch hX0 (t := q.2) ⟨hA2 q hq, by
        have := hmax' q hq; linarith⟩
      exact ⟨((e ⟨q.1, (hlt q hq).le⟩ : Iic T'), x), fun _ => ⟨⟨(hlt q hq).le, rfl⟩, hx⟩⟩
    · exact ⟨default, fun h => absurd h hq⟩
  choose f hf' using key
  have hmaps : MapsTo f s {q : ℝ × ℝ | XP (pos (con Φ θ H) 0)
      (ex fun r => a.u (stretch X r)) q.1 q.2} := fun q hq => by
    obtain ⟨⟨h3, h4⟩, h5⟩ := hf' q hq
    have g1 := germ_of_iso e he ⟨q.1, h3⟩ (hlt q hq)
    have g2 := germ_stretch hX0 a.u (f q).2
    rw [h5] at g2
    have h6 := (XP.of_cross (hs hq)).germ g1 (Germ.symm g2)
    rw [h4] at h6
    exact h6
  have hinj : InjOn f s := fun q hq q' hq' heq => by
    obtain ⟨⟨h3, h4⟩, h5⟩ := hf' q hq
    obtain ⟨⟨h3', h4'⟩, h5'⟩ := hf' q' hq'
    rw [heq] at h4 h5
    have h6 : e ⟨q.1, h3⟩ = e ⟨q'.1, h3'⟩ := Subtype.ext (h4.trans h4'.symm)
    have h7 := congrArg Subtype.val (e.injective h6)
    exact Prod.ext h7 (h5.symm.trans h5')
  have h8 := (encard_le_encard_of_injOn hmaps hinj).trans hcount
  rw [hcard] at h8
  exact absurd (by exact_mod_cast h8 : N + 1 ≤ N) (by omega)

end IGBlueprint.Lib.N29_12Fin
